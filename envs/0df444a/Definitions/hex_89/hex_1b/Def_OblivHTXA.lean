-- Prove2me | Definitions.hex_89.hex_1b.Def_OblivHTXA
-- name    : OblivHTXA
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-11T22:54:46.814066+00:00
-- url     : https://prove2.me/theorems/891bc2d8-2cf8-5c05-87c4-254c2c6f2025
-- title:
--   Composable hash tables secure against build-trace-adaptive lookups
-- statement:
--   (definitions). Security of a composable hash table against lookup strategies chosen
--   after the build trace: `realWithXA`/`realExpXA` (real experiment of `Def_OblivHT2` where the lookups follow
--   `ab tb` for the real build trace `tb`), `idealExpXA` (ideal experiment with the lookups of `ab t₀` for the
--   simulated build trace `t₀`), `HTSecureXA` (one simulator and one admissible stash kernel for every family
--   `ab` of valid adversaries with common input). Constant families give back `HTSecureX`.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892, https://eprint.iacr.org/2018/892, Section 8 (CombHT), Section 9 (use inside the ORAM)

import Mathlib
import Definitions.hex_fb.hex_11.Def_OblivHT2

/-!
# Composable oblivious hash tables: lookup strategies chosen after the build trace

Strengthening of `OblivHT2.HTSecureX` (`Def_OblivHT2`). Published definitions are reused
unchanged; nothing here modifies them.

In `HTSecureX` the adversary is one deterministic `OblivHT.Adversary`, whose `next` reads only the
lookup history. When a hash table is used inside a larger oblivious algorithm (OptORAMa,
eprint 2018/892, Construction 9.1), the table's `Build` runs inside an access whose trace the
outer adversary sees before it chooses the keys that reach the table's first `Lookup`. The keys
looked up may therefore depend on the table's **build trace**. `HTSecureX` does not cover this
and does not imply it.

* An *adaptive adversary* is a family `ab : Trace → OblivHT.Adversary w n` with a common input
  `I` (`∀ t, (ab t).input = I`): after `Build` with trace `tb`, the lookups follow `ab tb`.
* `realWithXA` / `realExpXA`: the real experiment of `Def_OblivHT2` (exported stashes, oracle,
  secret input order) with lookups driven by `ab tb` for the real build trace `tb`.
* `idealExpXA`: the ideal experiment of `Def_OblivHT2` with lookups driven by `ab t₀`, where `t₀`
  is the simulated build trace. The stash kernel `κ` is the published `StashKernel` type; it
  receives the keys queried by `ab t₀`.
* `HTSecureXA`: one simulator and one admissible kernel serve every valid adaptive adversary.
  Constant families `fun _ => a` give back `realWithX` / `idealExpX` definitionally, so
  `HTSecureXA` implies `HTSecureX`.
-/

namespace OblivHTXA

open OblivRAM OblivHT OblivHT2

variable {w K n : ℕ}

/-- Real experiment with exported stashes for a fixed oracle `O` and input order `π`, where the
lookup strategy `ab tb` is chosen after seeing the build trace `tb`. -/
noncomputable def realWithXA (m₁ m₂ : ℕ) (M : Machine w K) (fuel : ℕ) (O : Oracle w)
    (I : Fin n → Elem w) (ab : Trace → OblivHT.Adversary w n) (T : ℕ) (π : Equiv.Perm (Fin n)) :
    PMF (Option (OutcomeX w n m₁ m₂)) :=
  (M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ π))).bind fun
    | none => PMF.pure none
    | some (r1, mem1, tb) =>
      (realLookupsX M fuel O (ab tb) (readArrAt (3 * n) m₁ mem1)
          (readArrAt (3 * n + 3 * m₁) m₂ mem1) T r1 mem1 []).bind fun
        | none => PMF.pure none
        | some (r2, mem2, h) =>
          (M.run O fuel (setIn r2 extractCmd) mem2).map fun
            | none => none
            | some (_, mem3, te) => some (tb, readArrAt (3 * n) m₁ mem1,
                readArrAt (3 * n + 3 * m₁) m₂ mem1, h, readArr n mem3, te)

/-- Real experiment: uniformly random oracle and secret uniformly random input order. -/
noncomputable def realExpXA (m₁ m₂ : ℕ) (M : Machine w K) (fuel : ℕ) (I : Fin n → Elem w)
    (ab : Trace → OblivHT.Adversary w n) (T : ℕ) : PMF (Option (OutcomeX w n m₁ m₂)) :=
  (PMF.uniformOfFintype (Oracle w)).bind fun O =>
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π => realWithXA m₁ m₂ M fuel O I ab T π

/-- The table part of an ideal extract: the input elements that are neither placed in a stash
nor looked up. -/
noncomputable def tableOf {m₁ m₂ : ℕ} (I : Fin n → Elem w)
    (f : (Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n))) (Q : List (Option (Word w))) :
    Fin n → Elem w :=
  fun i => by
    classical
    exact if Placed f.1 i ∨ Placed f.2 i then none else unvisited I Q i

/-- Ideal experiment with exported stashes (`Sim T` gives `T + 2` traces: build, `T` lookups,
extract), where the lookup strategy `ab t₀` is chosen after seeing the simulated build trace
`t₀`. -/
noncomputable def idealExpXA (m₁ m₂ : ℕ) (Sim : ℕ → PMF (List Trace))
    (κ : StashKernel w n m₁ m₂) (I : Fin n → Elem w) (ab : Trace → OblivHT.Adversary w n)
    (T : ℕ) : PMF (Option (OutcomeX w n m₁ m₂)) :=
  (Sim T).bind fun L =>
    (κ I (queried (ab (L.getD 0 [])) (idealLookups (ab (L.getD 0 [])) (fun i => L.getD i []) T []))
        (L.getD 0 []) (idealLookups (ab (L.getD 0 [])) (fun i => L.getD i []) T [])).bind fun f =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin m₁))).bind fun (σ₁ : Equiv.Perm (Fin m₁)) =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin m₂))).bind fun (σ₂ : Equiv.Perm (Fin m₂)) =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun (σ : Equiv.Perm (Fin n)) =>
        some (L.getD 0 [], placeArr I f.1 ∘ ⇑σ₁, placeArr I f.2 ∘ ⇑σ₂,
          idealLookups (ab (L.getD 0 [])) (fun i => L.getD i []) T [],
          tableOf I f (queried (ab (L.getD 0 []))
            (idealLookups (ab (L.getD 0 [])) (fun i => L.getD i []) T [])) ∘ ⇑σ,
          L.getD (T + 1) [])

/-- **Statistical security against build-trace-adaptive adversaries**, with exported stashes of
`m₁`, `m₂` slots and error `ε`: one simulator and one admissible stash kernel serve every family
`ab` of valid adversaries with common input `I`. -/
def HTSecureXA (n m₁ m₂ : ℕ) (M : Machine w K) (fuel : ℕ) (ε : ℝ) : Prop :=
  ∃ (Sim : ℕ → PMF (List Trace)) (κ : StashKernel w n m₁ m₂), KernelOK κ ∧
    ∀ (I : Fin n → Elem w) (ab : Trace → OblivHT.Adversary w n) (T : ℕ),
      (∀ t, (ab t).input = I) → (∀ t, Valid (ab t)) →
      OblivRAM.Close (realExpXA m₁ m₂ M fuel I ab T) (idealExpXA m₁ m₂ Sim κ I ab T) ε

end OblivHTXA


