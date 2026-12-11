-- Prove2me | Definitions.hex_fb.hex_11.Def_OblivHT2
-- name    : OblivHT2
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-10T15:50:02.90966+00:00
-- url     : https://prove2.me/theorems/fb112855-c2ad-5388-a8b2-7552f7c3a729
-- title:
--   Composable oblivious hash tables: instance tags, space bounds, exported stashes
-- statement:
--   An interface extension of the published `OblivHT` (Functionality 4.7) on `OblivRAM` machines, as hash tables are used inside OptORAMa (Remark 8.10, Construction 9.1). `OblivRAM` and `OblivHT` are reused unchanged.
--
--   1. **Oracle domain separation.** `QueriesWithin M τ b c`: every random-oracle query $x=(x_0,x_1,x_2)$ of $M$ has $x_2=\tau$ and $b\le x_1<b+c$. Machines with disjoint query domains see independent parts of one uniform oracle, so a caller can run many tables from one oracle.
--   2. **Exported stashes.** After Build, the caller copies the $m_1$ elements in cells $[3n,3n+3m_1)$ and the $m_2$ elements in $[3n+3m_1,3n+3m_1+3m_2)$ into private storage (modelled as an invisible copy). Every Lookup $k$ still runs the machine on $k$, with command $(1,k,2)$ if $k$ is in stash 1, $(1,k,3)$ if in stash 2 only, and the published $(1,k,1)$ otherwise; the recorded answer is the stash value if present, else the machine's. Extract outputs the table part $[0,3n)$.
--   3. **Real experiment.** Uniform oracle, secret uniform permutation $\pi$ of the input; Build on $I\circ\pi$, $T$ adaptive lookups, Extract. Outcome: (build trace, stash 1, stash 2, lookup history, table part, extract trace), or $\bot$ on fuel exhaustion.
--   4. **Ideal experiment.** Traces from a simulator that sees only $T$; answers are the true values in $I$. A stash kernel $\kappa(I,Q,t_b,h)$ chooses placements $f_1:[m_1]\to[n]\cup\{\bot\}$, $f_2:[m_2]\to[n]\cup\{\bot\}$ that are injective, disjoint, and place only real elements; each stash is $I\circ f_i$ composed with a fresh uniform permutation of its slots. The table part is the input with placed and looked-up elements replaced by dummies, composed with a fresh uniform permutation.
--   5. `HTSecureX n m₁ m₂ M fuel ε`: there exist a simulator and an admissible kernel such that, for every valid adversary (distinct real keys, no real key looked up twice) and every $T$, real and ideal outcome laws are $\varepsilon$-close in statistical distance.
--   6. `HTCostX n m₁ m₂ M fuel Cb Cl Ce Sp`: in every completed run (any oracle, permutation, coins, adversary) Build makes $\le C_b$, each Lookup $\le C_l$ and Extract $\le C_e$ memory accesses, and every address touched is $<S_p$.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892 (Nov 2020 version), https://eprint.iacr.org/2018/892, Construction 8.7 step 9, Remark 8.10, Construction 9.1 steps 3(a)i, 6c, 6(e)ii-iii; interface extension of Functionality 4.7 (published definition OblivHT)

import Mathlib
import Definitions.hex_6e.hex_7f.Def_OblivHT

/-!
# Composable oblivious hash tables: instance tags, space bounds, exported stashes

Interface extension of `Def_OblivHT` (OptORAMa, eprint 2018/892, Construction 8.7 step 9,
Remark 8.10 and Construction 9.1 steps 3(a)i, 6c, 6(e)ii–iii). Published definitions are reused
unchanged; nothing here modifies them.

* `QueriesWithin M τ b c`: every random-oracle query of `M` has word 2 equal to `τ` and word 1
  in `[b, b + c)`. Machines with disjoint query domains see independent parts of one uniformly
  random oracle, so a caller can run many tables (one per bin / level / rebuild) from its own
  single oracle (domain separation).
* Two exported stashes (`m₁` and `m₂` slots; CombHT exports the overflow-pile stash and the
  merged stash, Construction 9.1 `whichStash ∈ {overflow, stashes}`; leaf tables use `m₂ = 0`):
  after `Build`, the caller copies the elements stored at cells `[3n, 3n + 3m₁)` and
  `[3n + 3m₁, 3n + 3m₁ + 3m₂)` (3 words per element, layout of `Def_OblivHT`) into private
  storage (in OptORAMa: the oblivious dictionary). The experiment models this copy as invisible.
  Every `Lookup k` still runs the machine on the real key (Construction 9.1, footnote 16); the
  command is `(1, k, 2)` resp. `(1, k, 3)` when `k` is in the caller's copy of stash 1 resp. 2
  (`lookupCmdX`; e.g. BigHT then visits a random major bin, Construction 7.1 Lookup step 3),
  else the published `(1, k, 1)`. The recorded answer is the caller's: from its copy if `k` is
  there, else the machine's. `Extract` outputs the table part only (cells `[0, 3n)`).
* Ideal (`idealExpX`): traces from a simulator that sees only `T`; answers from the input; the
  two stashes are placements `f₁ : Fin m₁ → Option (Fin n)`, `f₂ : Fin m₂ → Option (Fin n)`
  (jointly injective, real elements only) drawn from a kernel `κ` that may depend on the input,
  the queried keys, the simulated build trace and the ideal lookup history — which elements
  overflow is correlated with the bins later revealed by lookups, and a caller never shows the
  stashes to the adversary, so only their *sets* are left to `κ` — each composed with a fresh
  uniform permutation of its slots (so a caller can merge them back with `Intersperse`); the
  table part is the remaining unvisited elements composed with a fresh uniform permutation.
* `HTCostX`: per-phase access bounds as in `HTCost`, plus a space bound: every address touched by
  `Build`, `Lookup`, `Extract` is `< Sp` (a caller reserves `[0, max Sp (3n + 3m₁ + 3m₂))`).
-/

namespace OblivHT2

open OblivRAM OblivHT

variable {w K n : ℕ}

/-- Oracle domain separation: every query `x` of `M` has `x 2 = τ` and `b ≤ x 1 < b + c`. -/
def QueriesWithin (M : Machine w K) (τ b c : ℕ) : Prop :=
  ∀ (r : Regs w K) (x : Fin 3 → Word w) (nx : Word w → Regs w K),
    M.step r = Op.query x nx → ((x 2 : ℕ) = τ ∧ b ≤ (x 1 : ℕ) ∧ (x 1 : ℕ) < b + c)

/-- The array of `m` elements stored from address `base` (3 words per element). -/
def readArrAt (base m : ℕ) (mem : Mem w) : Fin m → Elem w :=
  fun i => decElem fun j => mem (base + 3 * i + j)

/-- Value stored under key `k` in an array (some choice if several; `none` if absent). -/
noncomputable def findKey {m : ℕ} (S : Fin m → Elem w) (k : Word w) : Option (Word w) := by
  classical
  exact if h : ∃ i v, S i = some (k, v) then some (Classical.choose (Classical.choose_spec h))
    else none

/-- Lookup command given the caller's stash copies: `(1, k, 2)` if `k` is in stash 1,
`(1, k, 3)` if in stash 2 (and not in stash 1), otherwise the published `lookupCmd`. -/
noncomputable def lookupCmdX {m₁ m₂ : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) :
    Option (Word w) → Fin 3 → Word w
  | none => lookupCmd none
  | some k =>
    if (findKey S₁ k).isSome then ![Word.ofNat w 1, k, Word.ofNat w 2]
    else if (findKey S₂ k).isSome then ![Word.ofNat w 1, k, Word.ofNat w 3]
    else lookupCmd (some k)

/-- The caller's answer: from its stash copies if the key is there, else the machine's. -/
noncomputable def combAnswer {m₁ m₂ : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) :
    Option (Word w) → Option (Word w) → Option (Word w)
  | none, a => a
  | some k, a =>
    match findKey S₁ k, findKey S₂ k with
    | some v, _ => some v
    | none, some v => some v
    | none, none => a

/-- Outcome: build trace, exported stashes 1 and 2, lookup history, extract output (table
part), extract trace. -/
abbrev OutcomeX (w n m₁ m₂ : ℕ) :=
  Trace × (Fin m₁ → Elem w) × (Fin m₂ → Elem w) × LHist w × (Fin n → Elem w) × Trace

noncomputable def realLookupsX {m₁ m₂ : ℕ} (M : Machine w K) (fuel : ℕ) (O : Oracle w)
    (a : OblivHT.Adversary w n) (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) :
    ℕ → Regs w K → Mem w → LHist w → PMF (Option (Regs w K × Mem w × LHist w))
  | 0, r, mem, h => PMF.pure (some (r, mem, h))
  | T + 1, r, mem, h =>
    (M.run O fuel (setIn r (lookupCmdX S₁ S₂ (a.next h))) mem).bind fun
      | none => PMF.pure none
      | some (r', mem', tr) =>
        realLookupsX M fuel O a S₁ S₂ T r' mem'
          (h ++ [(combAnswer S₁ S₂ (a.next h) (answer r'), tr)])

/-- Real experiment with exported stashes of `m₁`, `m₂` slots, fixed oracle `O` and input
order `π`. -/
noncomputable def realWithX (m₁ m₂ : ℕ) (M : Machine w K) (fuel : ℕ) (O : Oracle w)
    (a : OblivHT.Adversary w n) (T : ℕ) (π : Equiv.Perm (Fin n)) :
    PMF (Option (OutcomeX w n m₁ m₂)) :=
  (M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (a.input ∘ π))).bind fun
    | none => PMF.pure none
    | some (r1, mem1, tb) =>
      let S₁ := readArrAt (3 * n) m₁ mem1
      let S₂ := readArrAt (3 * n + 3 * m₁) m₂ mem1
      (realLookupsX M fuel O a S₁ S₂ T r1 mem1 []).bind fun
        | none => PMF.pure none
        | some (r2, mem2, h) =>
          (M.run O fuel (setIn r2 extractCmd) mem2).map fun
            | none => none
            | some (_, mem3, te) => some (tb, S₁, S₂, h, readArr n mem3, te)

/-- Real experiment: uniformly random oracle and secret uniformly random input order. -/
noncomputable def realExpX (m₁ m₂ : ℕ) (M : Machine w K) (fuel : ℕ)
    (a : OblivHT.Adversary w n) (T : ℕ) : PMF (Option (OutcomeX w n m₁ m₂)) :=
  (PMF.uniformOfFintype (Oracle w)).bind fun O =>
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π => realWithX m₁ m₂ M fuel O a T π

/-- Stash array described by a placement of input indices into its slots. -/
def placeArr {m : ℕ} (I : Fin n → Elem w) (f : Fin m → Option (Fin n)) : Fin m → Elem w :=
  fun p => match f p with
    | none => none
    | some i => I i

/-- Input index `i` is placed by `f`. -/
def Placed {m : ℕ} (f : Fin m → Option (Fin n)) (i : Fin n) : Prop := ∃ p, f p = some i

/-- Stash kernel: input, queried keys, build trace, lookup history ↦ law of the two stash
placements. -/
abbrev StashKernel (w n m₁ m₂ : ℕ) :=
  (Fin n → Elem w) → List (Option (Word w)) → Trace → LHist w →
    PMF ((Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n)))

/-- Admissible kernel: in its support, each placement is injective, the two placements are
disjoint, and only real input elements are placed. -/
def KernelOK {m₁ m₂ : ℕ} (κ : StashKernel w n m₁ m₂) : Prop :=
  ∀ I Q tb h (f : (Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n))),
    f ∈ (κ I Q tb h).support →
      (∀ p q i, f.1 p = some i → f.1 q = some i → p = q) ∧
      (∀ p q i, f.2 p = some i → f.2 q = some i → p = q) ∧
      (∀ p q i, f.1 p = some i → f.2 q = some i → False) ∧
      (∀ p i, f.1 p = some i → (I i).isSome) ∧ (∀ p i, f.2 p = some i → (I i).isSome)

/-- Ideal experiment with exported stashes (`Sim T` gives `T + 2` traces: build, `T` lookups,
extract). -/
noncomputable def idealExpX (m₁ m₂ : ℕ) (Sim : ℕ → PMF (List Trace))
    (κ : StashKernel w n m₁ m₂) (a : OblivHT.Adversary w n) (T : ℕ) :
    PMF (Option (OutcomeX w n m₁ m₂)) :=
  (Sim T).bind fun S =>
    let S' : ℕ → Trace := fun i => S.getD i []
    let h := idealLookups a S' T []
    (κ a.input (queried a h) (S' 0) h).bind fun f =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin m₁))).bind fun (σ₁ : Equiv.Perm (Fin m₁)) =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin m₂))).bind fun (σ₂ : Equiv.Perm (Fin m₂)) =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun (σ : Equiv.Perm (Fin n)) =>
        some (S' 0, placeArr a.input f.1 ∘ ⇑σ₁, placeArr a.input f.2 ∘ ⇑σ₂, h,
          (fun i => by
            classical
            exact if Placed f.1 i ∨ Placed f.2 i then none
              else unvisited a.input (queried a h) i) ∘ ⇑σ,
          S' (T + 1))

/-- Statistical security with exported stashes of `m₁`, `m₂` slots and error `ε`. -/
def HTSecureX (n m₁ m₂ : ℕ) (M : Machine w K) (fuel : ℕ) (ε : ℝ) : Prop :=
  ∃ (Sim : ℕ → PMF (List Trace)) (κ : StashKernel w n m₁ m₂), KernelOK κ ∧
    ∀ (a : OblivHT.Adversary w n) (T : ℕ), Valid a →
      OblivRAM.Close (realExpX m₁ m₂ M fuel a T) (idealExpX m₁ m₂ Sim κ a T) ε

/-- Cost and space: in every possible run (any oracle, order, coins, adversary) `Build` makes at
most `Cb`, each `Lookup` at most `Cl`, `Extract` at most `Ce` accesses, and every address
touched is `< Sp`. -/
def HTCostX (n m₁ m₂ : ℕ) (M : Machine w K) (fuel : ℕ) (Cb Cl Ce : ℝ) (Sp : ℕ) : Prop :=
  ∀ (O : Oracle w) (a : OblivHT.Adversary w n) (T : ℕ) (π : Equiv.Perm (Fin n))
    (x : OutcomeX w n m₁ m₂), some x ∈ (realWithX m₁ m₂ M fuel O a T π).support →
      (x.1.length : ℝ) ≤ Cb ∧ (∀ p ∈ x.2.2.2.1, (p.2.length : ℝ) ≤ Cl) ∧
      (x.2.2.2.2.2.length : ℝ) ≤ Ce ∧
      (∀ e ∈ x.1 ++ x.2.2.2.1.flatMap (fun p => p.2) ++ x.2.2.2.2.2, e.2 < Sp)

end OblivHT2


