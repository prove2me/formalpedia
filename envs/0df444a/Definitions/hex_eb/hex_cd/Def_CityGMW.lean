-- Prove2me | Definitions.hex_eb.hex_cd.Def_CityGMW
-- name    : CityGMW
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-04T22:23:25.313902+00:00
-- url     : https://prove2.me/theorems/ebcd2933-15e9-56b4-b988-eb1ae5c0f1fe
-- title:
--   GMW graph 3-colouring zero-knowledge protocol with a real commitment scheme
-- statement:
--   Model for the Goldreich–Micali–Wigderson zero-knowledge proof of graph 3-colourability. All randomness is uniform over finite types (`prob`); every adversary has finite nonempty coins. A colour commitment is `com : Fin 3 → ρ → C`; `Binding` is perfect binding; `advHide` and `advVHide` are hiding advantages for one commitment and for a vector of commitments indexed by the vertices, and `hybRed` is the fixed hybrid reduction between them. The honest prover commits to $\pi\circ\varphi$ for a uniform colour permutation $\pi$ and opens the challenged edge; `Accepts` checks both openings and that the colours differ. A `Prover` for $k$ sequential rounds chooses commitments and openings adaptively from its coins and previous challenges. A `Verifier` $V^*$ picks its challenge edge from its coins and the commitments. The simulator `zkSim V* t` makes $t$ independent attempts: each samples fresh $V^*$ coins, guesses an edge $e'=(u,w)$, commits to $\pi(0)$ on $u$, $\pi(1)$ on $w$ and $0$ elsewhere, and succeeds if $V^*$ challenges $e'$; it outputs the first success or `none`. `advZK` is a distinguisher's advantage between the real view and the simulator's output. `zkRed φ V* D` is the fixed reduction from zero knowledge to vector hiding: it distinguishes $\pi\circ\varphi$ from the colouring that agrees with it on a random edge and is $0$ elsewhere, re-commits the edge's endpoints itself, and accepts iff $V^*$ challenges that edge and $D$ accepts.
-- source:
--   Goldreich, Micali, Wigderson, Proofs that yield nothing but their validity or all languages in NP have zero-knowledge proof systems, J. ACM 38(3), 1991, https://doi.org/10.1145/116825.116852, Section 4 (graph 3-colourability protocol)

import Mathlib

/-!
# Zero-knowledge proofs for NP: the GMW graph 3-colouring protocol

The protocol of Goldreich, Micali and Wigderson (1986/1991) for a graph with vertex set `V`
and edge list `E : Finset (V × V)`, built from any non-interactive commitment scheme
`com : Fin 3 → ρ → C`:

1. the prover, holding a proper 3-colouring `φ`, samples a uniform colour permutation `π`
   and coins `r : V → ρ`, and sends `cm v = com (π (φ v)) (r v)` for every vertex `v`;
2. the verifier sends an edge `e = (u, w) ∈ E`;
3. the prover opens `cm u` and `cm w`; the verifier accepts iff both openings are valid and
   the two colours differ.

Soundness is stated for any (unbounded, adaptive) prover against `k` sequential
repetitions, and needs perfect binding. Zero knowledge is stated against any malicious
verifier `V*` and any distinguisher, for an explicit rewinding simulator `zkSim` that uses
`V*` as a black box, with the distinguishing advantage bounded by the hiding advantages of
explicit reductions `zkRed` and `hybRed` fixed in this file.

All randomness is uniform over finite types.
-/

namespace CityGMW

/-- Probability of an event under the uniform distribution on a finite type
(`0` if the type is empty). -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

/-- A randomized distinguisher with (nonempty, finite) coins `C` for inputs of type `I`. -/
structure Distinguisher (I : Type) where
  C : Type
  [fintypeC : Fintype C]
  [nonemptyC : Nonempty C]
  run : C → I → Bool

attribute [instance] Distinguisher.fintypeC Distinguisher.nonemptyC

/-- The distinguisher that always outputs `1`. -/
def Distinguisher.one (I : Type) : Distinguisher I where
  C := Unit
  run _ _ := true

/-! ## Commitments to colours -/

/-- A non-interactive commitment scheme for colours: coins `ρ`, commitments `C`. The
commitment to `a` with coins `r` is `com a r`; it is opened by revealing `(a, r)`. -/
structure Commit where
  ρ : Type
  [fintypeρ : Fintype ρ]
  [nonemptyρ : Nonempty ρ]
  C : Type
  com : Fin 3 → ρ → C

attribute [instance] Commit.fintypeρ Commit.nonemptyρ

/-- Perfect binding: a commitment has openings to at most one colour. -/
def Commit.Binding (Cm : Commit) : Prop :=
  ∀ a a' r r', Cm.com a r = Cm.com a' r' → a = a'

/-- A hiding adversary for one commitment: it picks two colours from its coins and then
guesses from the commitment. -/
structure Hider (Cm : Commit) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  choose : Ω → Fin 3 × Fin 3
  guess : Ω → Cm.C → Bool

attribute [instance] Hider.fintypeΩ Hider.nonemptyΩ

/-- Hiding advantage of `H`: acceptance on a commitment to the first colour versus the
second. -/
noncomputable def advHide (Cm : Commit) (H : Hider Cm) : ℝ :=
  |prob (fun w : H.Ω × Cm.ρ => H.guess w.1 (Cm.com (H.choose w.1).1 w.2) = true) -
    prob (fun w : H.Ω × Cm.ρ => H.guess w.1 (Cm.com (H.choose w.1).2 w.2) = true)|

/-- A hiding adversary for a vector of commitments indexed by `V`: it picks two colourings
`m₀, m₁ : V → Fin 3` and guesses from the vertex-wise commitments (independent coins). -/
structure VHider (Cm : Commit) (V : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  choose : Ω → (V → Fin 3) × (V → Fin 3)
  guess : Ω → (V → Cm.C) → Bool

attribute [instance] VHider.fintypeΩ VHider.nonemptyΩ

/-- Vector hiding advantage. -/
noncomputable def advVHide (Cm : Commit) {V : Type} [Fintype V] [DecidableEq V]
    (H : VHider Cm V) : ℝ :=
  |prob (fun w : H.Ω × (V → Cm.ρ) =>
      H.guess w.1 (fun v => Cm.com ((H.choose w.1).1 v) (w.2 v)) = true) -
    prob (fun w : H.Ω × (V → Cm.ρ) =>
      H.guess w.1 (fun v => Cm.com ((H.choose w.1).2 v) (w.2 v)) = true)|

/-- The hybrid reduction from vector hiding to single-commitment hiding. Fix the enumeration
`Fintype.equivFin V`; the reduction samples a position `i`, commits to `m₁` at positions
`< i` and to `m₀` at positions `> i` with its own coins, and places the challenge commitment
at position `i`. -/
noncomputable def hybRed (Cm : Commit) {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : VHider Cm V) : Hider Cm where
  Ω := H.Ω × Fin (Fintype.card V) × (V → Cm.ρ)
  choose w := ((H.choose w.1).1 ((Fintype.equivFin V).symm w.2.1),
    (H.choose w.1).2 ((Fintype.equivFin V).symm w.2.1))
  guess w c := H.guess w.1 (fun v =>
    if Fintype.equivFin V v < w.2.1 then Cm.com ((H.choose w.1).2 v) (w.2.2 v)
    else if Fintype.equivFin V v = w.2.1 then c
    else Cm.com ((H.choose w.1).1 v) (w.2.2 v))

/-! ## Graphs and colourings -/

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The edges of `E`, as a finite type. -/
abbrev Edge (E : Finset (V × V)) := {e : V × V // e ∈ E}

/-- `φ` is a proper 3-colouring of `E`. -/
def Proper (E : Finset (V × V)) (φ : V → Fin 3) : Prop := ∀ e ∈ E, φ e.1 ≠ φ e.2

/-- `E` is 3-colourable. -/
def Colorable (E : Finset (V × V)) : Prop := ∃ φ : V → Fin 3, Proper E φ

/-- An opening of the two endpoints of an edge: `((colour, coins), (colour, coins))`. -/
abbrev Opening (Cm : Commit) := (Fin 3 × Cm.ρ) × (Fin 3 × Cm.ρ)

/-- The verifier's decision on commitments `cm`, challenge edge `e` and opening `o`. -/
def Accepts (Cm : Commit) {E : Finset (V × V)} (cm : V → Cm.C) (e : Edge E)
    (o : Opening Cm) : Prop :=
  Cm.com o.1.1 o.1.2 = cm e.1.1 ∧ Cm.com o.2.1 o.2.2 = cm e.1.2 ∧ o.1.1 ≠ o.2.1

/-- The honest prover's commitments, for colouring `φ`, permutation `π` and coins `r`. -/
def honestCommit (Cm : Commit) (φ : V → Fin 3) (π : Equiv.Perm (Fin 3)) (r : V → Cm.ρ) :
    V → Cm.C :=
  fun v => Cm.com (π (φ v)) (r v)

/-- The honest prover's opening of edge `e`. -/
def honestOpen (Cm : Commit) {E : Finset (V × V)} (φ : V → Fin 3) (π : Equiv.Perm (Fin 3))
    (r : V → Cm.ρ) (e : Edge E) : Opening Cm :=
  ((π (φ e.1.1), r e.1.1), (π (φ e.1.2), r e.1.2))

/-! ## Soundness: sequential repetition against adaptive provers -/

/-- A (cheating, unbounded) prover for `k` sequential rounds: in each round its commitments
and its openings are arbitrary functions of its coins and of the challenges of the previous
rounds. -/
structure Prover (Cm : Commit) (V : Type) (E : Finset (V × V)) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  commit : Ω → List (Edge E) → (V → Cm.C)
  reveal : Ω → List (Edge E) → Edge E → Opening Cm

attribute [instance] Prover.fintypeΩ Prover.nonemptyΩ

/-- The challenges of the rounds before round `i`. -/
def history {E : Finset (V × V)} {k : ℕ} (ch : Fin k → Edge E) (i : Fin k) : List (Edge E) :=
  List.ofFn fun j : Fin i.val => ch ⟨j.val, lt_trans j.isLt i.isLt⟩

/-- The verifier accepts all `k` rounds against prover `P` with coins `ω` and challenges
`ch`. -/
def AcceptsAll (Cm : Commit) {E : Finset (V × V)} (P : Prover Cm V E) (k : ℕ) (ω : P.Ω)
    (ch : Fin k → Edge E) : Prop :=
  ∀ i : Fin k, Accepts Cm (P.commit ω (history ch i)) (ch i)
    (P.reveal ω (history ch i) (ch i))

/-! ## Zero knowledge -/

/-- A malicious verifier: coins `Ω`, and a challenge edge chosen from the commitments. -/
structure Verifier (Cm : Commit) (V : Type) (E : Finset (V × V)) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  chal : Ω → (V → Cm.C) → Edge E

attribute [instance] Verifier.fintypeΩ Verifier.nonemptyΩ

/-- The view of `V*`: its coins, the commitments, and the opening it receives. -/
abbrev View (Cm : Commit) {E : Finset (V × V)} (Vf : Verifier Cm V E) :=
  Vf.Ω × (V → Cm.C) × Opening Cm

/-- The real view, from `V*`'s coins `ω` and the honest prover's `π`, `r`. -/
def realView (Cm : Commit) {E : Finset (V × V)} (φ : V → Fin 3) (Vf : Verifier Cm V E)
    (ω : Vf.Ω) (π : Equiv.Perm (Fin 3)) (r : V → Cm.ρ) : View Cm Vf :=
  (ω, honestCommit Cm φ π r,
    honestOpen Cm φ π r (Vf.chal ω (honestCommit Cm φ π r)))

/-- The simulator's colouring for a guessed edge `e = (u, w)`: `π 0` on `u`, `π 1` on `w`,
and `0` elsewhere. -/
def simColoring {E : Finset (V × V)} (e : Edge E) (π : Equiv.Perm (Fin 3)) : V → Fin 3 :=
  fun v => if v = e.1.1 then π 0 else if v = e.1.2 then π 1 else 0

/-- Coins of one simulation attempt: `V*`'s coins, a guessed edge, a permutation, and
commitment coins. -/
abbrev AttemptCoins (Cm : Commit) {E : Finset (V × V)} (Vf : Verifier Cm V E) :=
  Vf.Ω × Edge E × Equiv.Perm (Fin 3) × (V → Cm.ρ)

/-- One simulation attempt: commit to `simColoring e' π`, run `V*`; if it challenges the
guessed edge `e'`, output the view, otherwise fail. -/
def attempt (Cm : Commit) {E : Finset (V × V)} (Vf : Verifier Cm V E)
    (a : AttemptCoins Cm Vf) : Option (View Cm Vf) :=
  let ψ := simColoring a.2.1 a.2.2.1
  let cm : V → Cm.C := fun v => Cm.com (ψ v) (a.2.2.2 v)
  if Vf.chal a.1 cm = a.2.1 then
    some (a.1, cm, ((ψ a.2.1.1.1, a.2.2.2 a.2.1.1.1), (ψ a.2.1.1.2, a.2.2.2 a.2.1.1.2)))
  else none

/-- The rewinding simulator with `t` independent attempts (fresh coins for `V*` in each):
it outputs the first successful attempt, or `none` if all `t` attempts fail. It uses `V*`
only as a black box and does not see the colouring. -/
def zkSim (Cm : Commit) {E : Finset (V × V)} (Vf : Verifier Cm V E) (t : ℕ)
    (s : Fin t → AttemptCoins Cm Vf) : Option (View Cm Vf) :=
  (List.ofFn fun i => attempt Cm Vf (s i)).findSome? id

/-- Zero-knowledge distinguishing advantage of `D` between the real view of `V*` and the
output of `zkSim` with `t` attempts. -/
noncomputable def advZK (Cm : Commit) {E : Finset (V × V)} (φ : V → Fin 3)
    (Vf : Verifier Cm V E) (t : ℕ) (D : Distinguisher (Option (View Cm Vf))) : ℝ :=
  |prob (fun w : D.C × Vf.Ω × Equiv.Perm (Fin 3) × (V → Cm.ρ) =>
      D.run w.1 (some (realView Cm φ Vf w.2.1 w.2.2.1 w.2.2.2)) = true) -
    prob (fun w : D.C × (Fin t → AttemptCoins Cm Vf) =>
      D.run w.1 (zkSim Cm Vf t w.2) = true)|

/-- The reduction from zero knowledge to vector hiding, for colouring `φ`, verifier `V*` and
distinguisher `D`. Coins: `D`'s coins `γ`, `V*`'s coins `ω`, an edge `e' = (u, w)`, a
permutation `π`, and fresh commitment coins `r'`. It chooses `m₀` = `π ∘ φ` on `u, w` and
`0` elsewhere, and `m₁ = π ∘ φ`. On commitments `cm` it replaces the commitments at `u` and
`w` by its own commitments to `π (φ u)`, `π (φ w)` with coins `r'`, runs `V*`, and accepts
iff `V*` challenges `e'` and `D` accepts the resulting view. -/
def zkRed (Cm : Commit) {E : Finset (V × V)} [Nonempty (Edge E)] (φ : V → Fin 3)
    (Vf : Verifier Cm V E) (D : Distinguisher (Option (View Cm Vf))) : VHider Cm V where
  Ω := D.C × Vf.Ω × Edge E × Equiv.Perm (Fin 3) × (V → Cm.ρ)
  choose w :=
    (fun v => if v = w.2.2.1.1.1 ∨ v = w.2.2.1.1.2 then w.2.2.2.1 (φ v) else 0,
      fun v => w.2.2.2.1 (φ v))
  guess w cm :=
    let cm' : V → Cm.C := fun v =>
      if v = w.2.2.1.1.1 ∨ v = w.2.2.1.1.2 then Cm.com (w.2.2.2.1 (φ v)) (w.2.2.2.2 v)
      else cm v
    decide (Vf.chal w.2.1 cm' = w.2.2.1) &&
      D.run w.1 (some (w.2.1, cm',
        ((w.2.2.2.1 (φ w.2.2.1.1.1), w.2.2.2.2 w.2.2.1.1.1),
          (w.2.2.2.1 (φ w.2.2.1.1.2), w.2.2.2.2 w.2.2.1.1.2))))

end CityGMW


