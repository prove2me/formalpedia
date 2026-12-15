-- Prove2me | Definitions.hex_bc.hex_5f.Def_NCTBatch145
-- name    : NCTBatch145
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:30:11.287507+00:00
-- url     : https://prove2.me/theorems/bc5f51fa-2009-5ba7-982f-9f9030ad4891
-- title:
--   Stability of strategy states under isometries
-- statement:
--   An isometry transports a strategy to a larger space. The state estimates bound changes in its score, including the magic square checks of the honest strategy.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Introspection/IsometricStrategy.lean
--   Companion modules in the same revision include MIPRE.Foundations.Introspection.StateStability, MIPRE.Foundations.Introspection.HonestMagicSquareGame.

import Definitions.hex_aa.hex_c7.Def_NCTBatch115
import Definitions.hex_9c.hex_04.Def_NCTBatch082
import Definitions.hex_b3.hex_7c.Def_NCTBatch075
import Definitions.hex_7b.hex_30.Def_NCTSof12
import Definitions.hex_00.hex_7f.Def_NCTBatch099
import Definitions.hex_69.hex_6a.Def_NCTBatch034

/- MIPRE.Foundations.Introspection.StateStability -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Replacing the state after Pauli extraction

For fixed projective measurements, changing two normalized state vectors by
squared norm `eta` changes every test, and the whole game value, by at most
`2 sqrt(eta)`. This supplies the actual value estimate used with the state
approximation in introspection, in addition to its scalar error absorption.

In a bipartite model the second state is a vector `φ` of the model's Hilbert space, and the model
with its state replaced by it is `Ψ.withState φ` (Phase 4 of `planning/mipco-track.md`).
-/

noncomputable section

namespace MIPRE.Introspection

open Finset
open scoped InnerProductSpace

set_option linter.unusedSectionVars false

section State

variable {𝒞 : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] (Ψ : StateModel 𝒞)
  {C : Type*} [Fintype C] [DecidableEq C]

/-- A contraction's quadratic form is Lipschitz on the unit sphere. -/
theorem qform_state_stability (φ : Ψ.H) (hv : ‖Ψ.ψ‖ = 1) (hw : ‖φ‖ = 1) (R : 𝒞)
    (hR : Ψ.Bnd R 1) :
    |Ψ.qform R - (Ψ.withState φ).qform R| ≤ 2 * ‖Ψ.ψ - φ‖ := by
  have hvR : ‖Ψ.π R Ψ.ψ‖ ≤ 1 := by simpa only [hv, one_mul] using hR Ψ.ψ
  have hdR : ‖Ψ.π R (Ψ.ψ - φ)‖ ≤ ‖Ψ.ψ - φ‖ := by simpa only [one_mul] using hR (Ψ.ψ - φ)
  have h1 : |(⟪Ψ.ψ - φ, Ψ.π R Ψ.ψ⟫_ℂ).re| ≤ ‖Ψ.ψ - φ‖ :=
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (by nlinarith [norm_nonneg (Ψ.ψ - φ)]))
  have h2 : |(⟪φ, Ψ.π R (Ψ.ψ - φ)⟫_ℂ).re| ≤ ‖Ψ.ψ - φ‖ := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [hw, one_mul]
    exact hdR
  have heq : Ψ.qform R - (Ψ.withState φ).qform R =
      (⟪Ψ.ψ - φ, Ψ.π R Ψ.ψ⟫_ℂ).re + (⟪φ, Ψ.π R (Ψ.ψ - φ)⟫_ℂ).re := by
    rw [StateModel.withState_qform]
    show (⟪Ψ.ψ, Ψ.π R Ψ.ψ⟫_ℂ).re - _ = _
    simp only [inner_sub_left, map_sub, inner_sub_right, Complex.sub_re]
    ring
  rw [heq]
  exact (abs_add_le _ _).trans (by linarith)

/-- The accepted effect of any event in a PVM is a contraction. -/
theorem pvm_event_bound {M : C → 𝒞} (hM : IsPVMIn M) (s : Finset C) :
    Ψ.Bnd (∑ c ∈ s, M c) 1 := by
  have hc := hM.coarse (fun c => decide (c ∈ s))
  have hs : univ.filter (fun c => decide (c ∈ s) = true) = s := by ext c; simp
  have hp := hc.isStarProjection true
  rw [hs] at hp
  exact Ψ.bnd_one_of_isStarProjection hp

/-- A change in state changes any PVM event by at most twice the vector distance. -/
theorem pvm_event_state_stability (φ : Ψ.H) (hv : ‖Ψ.ψ‖ = 1) (hw : ‖φ‖ = 1)
    {M : C → 𝒞} (hM : IsPVMIn M) (s : Finset C) :
    |(∑ c ∈ s, Ψ.qform (M c)) - ∑ c ∈ s, (Ψ.withState φ).qform (M c)| ≤ 2 * ‖Ψ.ψ - φ‖ := by
  rw [← Ψ.qform_sum, ← (Ψ.withState φ).qform_sum]
  exact qform_state_stability Ψ φ hv hw _ (pvm_event_bound Ψ hM s)

end State

section Game

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] (Ψ : BipartiteModel 𝒞 𝒜 ℬ)
  {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [DecidableEq A] [Fintype B]
  [DecidableEq B]

/-- State replacement for one concrete decision predicate. -/
theorem testAcceptance_state_stability (φ : Ψ.H) (hΨ : ‖Ψ.ψ‖ = 1) (hφ : ‖φ‖ = 1)
    (D : A → B → Bool) (M : A → 𝒜) (Q : B → ℬ) (hM : IsPVMIn M) (hQ : IsPVMIn Q) {η : ℝ}
    (hd : ‖Ψ.ψ - φ‖ ^ 2 ≤ η) :
    |testAcceptance Ψ D M Q - testAcceptance (Ψ.withState φ) D M Q| ≤ 2 * Real.sqrt η := by
  have h := pvm_event_state_stability Ψ.toStateModel φ hΨ hφ (joint_isPVM Ψ M Q hM hQ)
    (univ.filter fun ab : A × B => D ab.1 ab.2)
  have hn : ‖Ψ.ψ - φ‖ ≤ Real.sqrt η := by
    have ht := Real.sqrt_le_sqrt hd
    rwa [Real.sqrt_sq (norm_nonneg _)] at ht
  have ht := h.trans (mul_le_mul_of_nonneg_left hn (by norm_num : (0 : ℝ) ≤ 2))
  simp only [sum_filter, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul] at ht
  simp only [testAcceptance, BipartiteModel.bornProb, BipartiteModel.withState_πA,
    BipartiteModel.withState_πB, ite_mul, one_mul, zero_mul]
  exact ht

/-- The full normalized question distribution preserves the same state-replacement bound. -/
theorem povmValue_state_stability [PartialOrder 𝒜] [StarOrderedRing 𝒜] [PartialOrder ℬ]
    [StarOrderedRing ℬ] (G : Game X Y A B) (φ : Ψ.H) (hΨ : ‖Ψ.ψ‖ = 1) (hφ : ‖φ‖ = 1)
    (MA : X → POVMIn A 𝒜) (MB : Y → POVMIn B ℬ) (hMA : ∀ x, IsPVMIn (MA x).op)
    (hMB : ∀ y, IsPVMIn (MB y).op) {η : ℝ} (hd : ‖Ψ.ψ - φ‖ ^ 2 ≤ η) :
    |Ψ.povmValue G MA MB - (Ψ.withState φ).povmValue G MA MB| ≤ 2 * Real.sqrt η := by
  have hpoint x y := testAcceptance_state_stability Ψ φ hΨ hφ (G.D x y)
    (fun a => (MA x).op a) (fun b => (MB y).op b) (hMA x) (hMB y) hd
  change ∀ x y, |Ψ.condWin G MA MB x y - (Ψ.withState φ).condWin G MA MB x y| ≤
    2 * Real.sqrt η at hpoint
  have heq : Ψ.povmValue G MA MB - (Ψ.withState φ).povmValue G MA MB =
      ∑ x, ∑ y, G.μ x y * (Ψ.condWin G MA MB x y - (Ψ.withState φ).condWin G MA MB x y) := by
    simp only [BipartiteModel.povmValue, mul_sub, sum_sub_distrib]
  rw [heq]
  calc
    _ ≤ ∑ x, ∑ y, |G.μ x y * (Ψ.condWin G MA MB x y - (Ψ.withState φ).condWin G MA MB x y)| :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ x, ∑ y, G.μ x y * (2 * Real.sqrt η) := by
      apply sum_le_sum
      intro x _
      apply sum_le_sum
      intro y _
      rw [abs_mul, abs_of_nonneg (G.μ_nonneg x y)]
      exact mul_le_mul_of_nonneg_left (hpoint x y) (G.μ_nonneg x y)
    _ = _ := by
      simp_rw [← sum_mul]
      rw [G.μ_sum_one, one_mul]

/-- Transfer a game's failure bound to the nearby ideal state. -/
theorem povmValue_failure_transfer [PartialOrder 𝒜] [StarOrderedRing 𝒜] [PartialOrder ℬ]
    [StarOrderedRing ℬ] (G : Game X Y A B) (φ : Ψ.H) (hΨ : ‖Ψ.ψ‖ = 1) (hφ : ‖φ‖ = 1)
    (MA : X → POVMIn A 𝒜) (MB : Y → POVMIn B ℬ) (hMA : ∀ x, IsPVMIn (MA x).op)
    (hMB : ∀ y, IsPVMIn (MB y).op) {ε η : ℝ} (hfail : 1 - Ψ.povmValue G MA MB ≤ ε)
    (hd : ‖Ψ.ψ - φ‖ ^ 2 ≤ η) :
    1 - (Ψ.withState φ).povmValue G MA MB ≤ ε + 2 * Real.sqrt η := by
  have h := (abs_le.mp (povmValue_state_stability Ψ G φ hΨ hφ MA MB hMA hMB hd)).2
  linarith

end Game

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.HonestMagicSquareGame -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/






section

/-! # Perfect PCC play of the actual Magic Square game

The arbitrary anticommuting pair is extended by one qubit. Constraint triples
are encoded as assignments with zeroes outside the queried constraint. This
file uses the existing game's exact distribution and decision predicate.
-/

noncomputable section

namespace MIPRE.Introspection.HonestMagicSquare

open Matrix Finset LCS LCS.MagicSquare Classical

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Extend the three reported bits by zero outside the queried constraint. -/
def assignment (c : Fin layout.r) (a : Fin 3 → ZMod 2) : Fin layout.s → ZMod 2 :=
  fun j => if j ∈ layout.V c then a (cellIdx c j) else 0

@[simp] theorem assignment_cell (c : Fin layout.r) (a : Fin 3 → ZMod 2) (j : Fin 3) :
    assignment c a (cell c j) = a j := by
  simp [assignment, cell_mem]

theorem assignment_parity (c : Fin layout.r) (a : Fin 3 → ZMod 2) :
    (∑ j ∈ layout.V c, assignment c a j) = a 0 + a 1 + a 2 := by
  rw [sum_cells]
  simp

def constraintAnswer (c : Fin layout.r) (a : Fin 3 → ZMod 2) : layout.Answer :=
  .inl (assignment c a)

/-- The actual shared answer alphabet, including zero effects for wrong shapes. -/
def questionOp (A B : Matrix I I ℂ) : layout.Question → layout.Answer →
    Matrix (I × Fin 2) (I × Fin 2) ℂ
  | .inl c => fibSum (constraintOp A B c) (constraintAnswer c)
  | .inr j => fibSum (variableOp A B j) Sum.inr

theorem questionOp_isPVM {A B : Matrix I I ℂ}
    (hA : IsObservable A) (hB : IsObservable B) (hAB : A * B = -(B * A))
    (q : layout.Question) : IsPVM (questionOp A B q) := by
  cases q with
  | inl c => exact isPVM_fibSum (constraintOp_isPVM hA hB hAB c) _
  | inr j => exact isPVM_fibSum (variableOp_isPVM hA hB hAB j) _

omit [DecidableEq I] in
theorem coarse_commute {X Y : Type*} [Fintype X] [Fintype Y]
    {U V : Type*} [DecidableEq U] [DecidableEq V]
    (M : X → Matrix I I ℂ) (N : Y → Matrix I I ℂ)
    (f : X → U) (g : Y → V) (hc : ∀ x y, Commute (M x) (N y)) (u : U) (v : V) :
    Commute (fibSum M f u) (fibSum N g v) := by
  unfold fibSum
  exact Commute.sum_left _ _ _ (fun x _ => Commute.sum_right _ _ _ (fun y _ => hc x y))

theorem questionOp_incidence_commute {A B : Matrix I I ℂ}
    (hAB : A * B = -(B * A)) (c : Fin layout.r) (j : Fin layout.s)
    (hj : j ∈ layout.V c) (a b : layout.Answer) :
    Commute (questionOp A B (.inl c) a) (questionOp A B (.inr j) b) := by
  apply coarse_commute
  intro x y
  have h := (variable_constraint_commute hAB c (cellIdx c j) x y).symm
  simpa only [cellIndex, cell_cellIdx hj] using h

theorem constraint_incidence_reject {A B : Matrix I I ℂ}
    (hA : IsObservable A) (hB : IsObservable B) (hAB : A * B = -(B * A))
    (c : Fin layout.r) (j : Fin layout.s) (hj : j ∈ layout.V c)
    (a : Fin 3 → ZMod 2) (b : ZMod 2)
    (hr : game.accepts (.inl c) (.inr j) (constraintAnswer c a) (.inr b) = false) :
    constraintOp A B c a * variableOp A B j b = 0 := by
  have hbad : ¬ (a 0 + a 1 + a 2 = game.b c ∧ a (cellIdx c j) = b) := by
    intro h
    have ht : game.accepts (.inl c) (.inr j) (constraintAnswer c a) (.inr b) = true := by
      simp only [LCS.Game.accepts, constraintAnswer, assignment_parity, h.1, decide_true]
      simp [hj, assignment, h.2]
    rw [ht] at hr
    contradiction
  simpa only [cellIndex, cell_cellIdx hj] using
    constraint_reject_zero hA hB hAB c a (cellIdx c j) b hbad

theorem questionOp_incidence_reject {A B : Matrix I I ℂ}
    (hA : IsObservable A) (hB : IsObservable B) (hAB : A * B = -(B * A))
    (c : Fin layout.r) (j : Fin layout.s) (hj : j ∈ layout.V c)
    (a b : layout.Answer) (hr : game.accepts (.inl c) (.inr j) a b = false) :
    questionOp A B (.inl c) a * questionOp A B (.inr j) b = 0 := by
  simp only [questionOp, fibSum]
  rw [Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro y hy
  have hx' : constraintAnswer c x = a := (Finset.mem_filter.mp hx).2
  have hy' : Sum.inr y = b := (Finset.mem_filter.mp hy).2
  apply constraint_incidence_reject hA hB hAB c j hj x y
  simpa only [hx', hy'] using hr

theorem positive_incidence (p q : layout.Question)
    (h : 0 < nonlocalGame.μ p q) :
    (∃ c j, p = .inl c ∧ q = .inr j ∧ j ∈ layout.V c) ∨
      (∃ c j, p = .inr j ∧ q = .inl c ∧ j ∈ layout.V c) := by
  change 0 < layout.questionDist p q at h
  cases p with
  | inl c =>
    cases q with
    | inl d => exact (lt_irrefl 0 h).elim
    | inr j =>
      have hj : j ∈ layout.V c := by
        by_contra hn
        simp [Layout.questionDist, hn] at h
      exact Or.inl ⟨c, j, rfl, rfl, hj⟩
  | inr j =>
    cases q with
    | inl c =>
      have hj : j ∈ layout.V c := by
        by_contra hn
        simp [Layout.questionDist, hn] at h
      exact Or.inr ⟨c, j, rfl, rfl, hj⟩
    | inr k => exact (lt_irrefl 0 h).elim

theorem questionOp_commute {A B : Matrix I I ℂ}
    (hAB : A * B = -(B * A)) (p q : layout.Question)
    (h : 0 < nonlocalGame.μ p q) (a b : layout.Answer) :
    Commute (questionOp A B p a) (questionOp A B q b) := by
  rcases positive_incidence p q h with ⟨c, j, rfl, rfl, hj⟩ | ⟨c, j, rfl, rfl, hj⟩
  · exact questionOp_incidence_commute hAB c j hj a b
  · exact (questionOp_incidence_commute hAB c j hj b a).symm

theorem questionOp_reject {A B : Matrix I I ℂ}
    (hA : IsObservable A) (hB : IsObservable B) (hAB : A * B = -(B * A))
    (p q : layout.Question) (h : 0 < nonlocalGame.μ p q) (a b : layout.Answer)
    (hr : nonlocalGame.D p q a b = false) : questionOp A B p a * questionOp A B q b = 0 := by
  rcases positive_incidence p q h with ⟨c, j, rfl, rfl, hj⟩ | ⟨c, j, rfl, rfl, hj⟩
  · exact questionOp_incidence_reject hA hB hAB c j hj a b hr
  · rw [(questionOp_incidence_commute hAB c j hj b a).eq.symm]
    apply questionOp_incidence_reject hA hB hAB c j hj b a
    simpa only [nonlocalGame, LCS.Game.toNonlocalGame_D, LCS.Game.accepts_symm] using hr

variable [Nonempty I]

/-- An actual PCC strategy for the existing Magic Square game, on twice the input dimension. -/
def strategy {A B : Matrix I I ℂ}
    (hA : IsObservable A) (hB : IsObservable B) (hAB : A * B = -(B * A)) :
    SyncStrategy nonlocalGame.doubled where
  d := Fintype.card (I × Fin 2)
  d_pos := Fintype.card_pos
  P :=
    { M := fun q a => registerOp (Fintype.equivFin (I × Fin 2)).symm (questionOp A B q.2 a)
      selfAdjoint := fun q a => by
        rw [Matrix.star_eq_conjTranspose]
        exact (registerOp_isPVM _ (questionOp_isPVM hA hB hAB q.2)).isSelfAdjoint a
      projective := fun q a => (registerOp_isPVM _ (questionOp_isPVM hA hB hAB q.2)).idem a
      normalized := fun q => (registerOp_isPVM _ (questionOp_isPVM hA hB hAB q.2)).sum_eq_one }

theorem doubled_positive (p q : Bool × layout.Question)
    (h : 0 < nonlocalGame.doubled.μ p q) :
    (p.1 = false ∧ q.1 = true) ∧ 0 < nonlocalGame.μ p.2 q.2 := by
  have ht : p.1 = false ∧ q.1 = true := by
    by_contra hn
    simp only [MIPRE.Game.doubled_μ, if_neg hn] at h
    exact (lt_irrefl 0 h).elim
  exact ⟨ht, by simpa only [MIPRE.Game.doubled_μ, if_pos ht] using h⟩

set_option backward.isDefEq.respectTransparency false in
theorem strategy_isPCC {A B : Matrix I I ℂ}
    (hA : IsObservable A) (hB : IsObservable B) (hAB : A * B = -(B * A)) :
    (strategy hA hB hAB).IsPCC := by
  intro p q h a b
  have hc := (questionOp_commute hAB p.2 q.2 (doubled_positive p q h).2 a b).eq
  have hh := congrArg (registerOp (Fintype.equivFin (I × Fin 2)).symm) hc
  simpa only [strategy, registerOp_mul] using hh

set_option backward.isDefEq.respectTransparency false in
theorem strategy_value {A B : Matrix I I ℂ}
    (hA : IsObservable A) (hB : IsObservable B) (hAB : A * B = -(B * A)) :
    (strategy hA hB hAB).value = 1 := by
  rw [SyncStrategy.value_eq_tracialValue]
  apply tracialValue_eq_one_of_re_eq_zero
  intro p q h a b hr
  obtain ⟨ht, hm⟩ := doubled_positive p q h
  have hd : nonlocalGame.D p.2 q.2 a b = false := by
    change (if p.1 = false ∧ q.1 = true then nonlocalGame.D p.2 q.2 a b else false) = false at hr
    simpa only [if_pos ht] using hr
  have hh := congrArg (registerOp (Fintype.equivFin (I × Fin 2)).symm)
    (questionOp_reject hA hB hAB p.2 q.2 hm a b hd)
  rw [show registerOp (Fintype.equivFin (I × Fin 2)).symm
    (0 : Matrix (I × Fin 2) (I × Fin 2) ℂ) = 0 from rfl] at hh
  have hz : (strategy hA hB hAB).P.M p a * (strategy hA hB hAB).P.M q b = 0 := by
    simpa only [strategy, registerOp_mul] using hh
  rw [hz, normalizedTrace_apply, Matrix.trace_zero, mul_zero, Complex.zero_re]

/-- The arbitrary anticommuting pair produces a perfect PCC strategy of local dimension `2|I|`. -/
theorem exists_perfectPCC {A B : Matrix I I ℂ}
    (hA : IsObservable A) (hB : IsObservable B) (hAB : A * B = -(B * A)) :
    ∃ S : SyncStrategy nonlocalGame.doubled,
      S.IsPCC ∧ S.value = 1 ∧ S.d = 2 * Fintype.card I := by
  refine ⟨strategy hA hB hAB, strategy_isPCC hA hB hAB, strategy_value hA hB hAB, ?_⟩
  simp [strategy, Fintype.card_prod, Nat.mul_comm]

end MIPRE.Introspection.HonestMagicSquare

end
end

/- MIPRE.Foundations.Introspection.IsometricStrategy -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Transporting a strategy through local isometries

Conjugating a PVM by a rectangular isometry normalizes it only on the
isometry's image. Assigning the image complement to a fixed outcome gives
an actual projective measurement on the whole target space. On the embedded
state this completion preserves all probabilities and every intertwining
identity exactly, including after an outcome map.
-/

noncomputable section
namespace MIPRE.Introspection
open Finset Matrix Classical
open scoped Kronecker ComplexOrder MatrixOrder
set_option linter.unusedSectionVars false

section Local
variable {H R A : Type*} [Fintype H] [DecidableEq H]
  [Fintype R] [DecidableEq R] [Fintype A]

/-- Conjugation into the image of a rectangular linear map. -/
def isometricImage (V : Matrix R H ℂ) (M : Matrix H H ℂ) : Matrix R R ℂ :=
  V * M * Vᴴ

theorem isometricImage_mul (V : Matrix R H ℂ) (hV : Vᴴ * V = 1)
    (M N : Matrix H H ℂ) :
    isometricImage V M * isometricImage V N = isometricImage V (M * N) := by
  unfold isometricImage
  calc
    _ = V * M * (Vᴴ * V) * N * Vᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hV]; simp only [Matrix.mul_one, Matrix.mul_assoc]

theorem isometricImage_conjTranspose (V : Matrix R H ℂ) (M : Matrix H H ℂ) :
    (isometricImage V M)ᴴ = isometricImage V Mᴴ := by
  simp only [isometricImage, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The orthogonal complement of the image of an isometry. -/
def isometricComplement (V : Matrix R H ℂ) : Matrix R R ℂ :=
  1 - isometricImage V 1

theorem isometricComplement_conjTranspose (V : Matrix R H ℂ) :
    (isometricComplement V)ᴴ = isometricComplement V := by
  rw [isometricComplement, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    isometricImage_conjTranspose, Matrix.conjTranspose_one]

theorem isometricComplement_mul_image (V : Matrix R H ℂ) (hV : Vᴴ * V = 1)
    (M : Matrix H H ℂ) : isometricComplement V * isometricImage V M = 0 := by
  rw [isometricComplement, Matrix.sub_mul, Matrix.one_mul,
    isometricImage_mul V hV, Matrix.one_mul, sub_self]

theorem isometricImage_mul_complement (V : Matrix R H ℂ) (hV : Vᴴ * V = 1)
    (M : Matrix H H ℂ) : isometricImage V M * isometricComplement V = 0 := by
  rw [isometricComplement, Matrix.mul_sub, Matrix.mul_one,
    isometricImage_mul V hV, Matrix.mul_one, sub_self]

theorem isometricComplement_idem (V : Matrix R H ℂ) (hV : Vᴴ * V = 1) :
    isometricComplement V * isometricComplement V = isometricComplement V := by
  unfold isometricComplement
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    isometricImage_mul V hV, Matrix.one_mul, sub_self, sub_zero]

theorem isometricComplement_mul (V : Matrix R H ℂ) (hV : Vᴴ * V = 1) :
    isometricComplement V * V = 0 := by
  rw [isometricComplement, Matrix.sub_mul, Matrix.one_mul, isometricImage,
    Matrix.mul_one, Matrix.mul_assoc, hV, Matrix.mul_one, sub_self]

/-- Put the image complement at one fixed outcome. -/
def isometricEffect (V : Matrix R H ℂ) (a₀ : A)
    (M : A → Matrix H H ℂ) (a : A) : Matrix R R ℂ :=
  isometricImage V (M a) + if a = a₀ then isometricComplement V else 0

/-- Completion of the conjugated effects is a PVM on the whole target. -/
theorem isometricEffect_isPVM (V : Matrix R H ℂ) (hV : Vᴴ * V = 1)
    (a₀ : A) {M : A → Matrix H H ℂ} (hM : IsPVM M) :
    IsPVM (isometricEffect V a₀ M) where
  isSelfAdjoint a := by
    unfold isometricEffect
    split_ifs <;> simp only [Matrix.conjTranspose_add, isometricImage_conjTranspose,
      hM.isSelfAdjoint, isometricComplement_conjTranspose, Matrix.conjTranspose_zero]
  idem a := by
    unfold isometricEffect
    split_ifs
    · rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        isometricImage_mul V hV, hM.idem, isometricImage_mul_complement V hV,
        isometricComplement_mul_image V hV, isometricComplement_idem V hV,
        add_zero, zero_add]
    · rw [add_zero, isometricImage_mul V hV, hM.idem]
  sum_eq_one := by
    simp only [isometricEffect, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
    rw [show (∑ a, isometricImage V (M a)) = isometricImage V (∑ a, M a) by
      simp only [isometricImage, Matrix.mul_sum, Matrix.sum_mul], hM.sum_eq_one]
    unfold isometricComplement
    abel

/-- The completed measurement intertwines with the original one. -/
theorem isometricEffect_intertwine (V : Matrix R H ℂ) (hV : Vᴴ * V = 1)
    (a₀ : A) (M : A → Matrix H H ℂ) (a : A) :
    isometricEffect V a₀ M a * V = V * M a := by
  unfold isometricEffect
  rw [Matrix.add_mul]
  have hi : isometricImage V (M a) * V = V * M a := by
    rw [isometricImage, Matrix.mul_assoc, hV, Matrix.mul_one]
  rw [hi]
  split_ifs <;> simp only [isometricComplement_mul V hV, Matrix.zero_mul, add_zero]

/-- Compression of the completed effect is precisely the source effect. -/
theorem isometricEffect_compress (V : Matrix R H ℂ) (hV : Vᴴ * V = 1)
    (a₀ : A) (M : A → Matrix H H ℂ) (a : A) :
    Vᴴ * (isometricEffect V a₀ M a * V) = M a := by
  rw [isometricEffect_intertwine V hV, ← Matrix.mul_assoc, hV, Matrix.one_mul]

/-- The concrete projective POVM on the isometry's target. -/
def isometricPOVM (V : Matrix R H ℂ) (hV : Vᴴ * V = 1)
    (a₀ : A) (M : POVM A H) (hM : IsPVM (fun a => (M.mats a).val)) : POVM A R :=
  (isometricEffect_isPVM V hV a₀ hM).toPOVM

theorem isometricPOVM_mats (V : Matrix R H ℂ) (hV : Vᴴ * V = 1)
    (a₀ : A) (M : POVM A H) (hM : IsPVM (fun a => (M.mats a).val)) (a : A) :
    ((isometricPOVM V hV a₀ M hM).mats a).val =
      isometricEffect V a₀ (fun a => (M.mats a).val) a := rfl

theorem isometricPOVM_isPVM (V : Matrix R H ℂ) (hV : Vᴴ * V = 1)
    (a₀ : A) (M : POVM A H) (hM : IsPVM (fun a => (M.mats a).val)) :
    IsPVM (fun a => ((isometricPOVM V hV a₀ M hM).mats a).val) :=
  isometricEffect_isPVM V hV a₀ hM

/-- Relabelled effects retain exact intertwining, including labels that
collect malformed source answers. -/
theorem isometricPOVM_map_intertwine {B : Type*} [Fintype B]
    (V : Matrix R H ℂ) (hV : Vᴴ * V = 1) (a₀ : A)
    (M : POVM A H) (hM : IsPVM (fun a => (M.mats a).val)) (f : A → B) (b : B) :
    (((isometricPOVM V hV a₀ M hM).map f).mats b).val * V =
      V * ((M.map f).mats b).val := by
  rw [POVM.map_mats, POVM.map_mats, Matrix.sum_mul, Matrix.mul_sum]
  simp only [isometricPOVM_mats]
  exact sum_congr rfl fun a _ =>
    isometricEffect_intertwine V hV a₀ (fun a => (M.mats a).val) a

end Local

section Bipartite
variable {H K R S A B X Y : Type*}
  [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]
  [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
  [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

/-- Tensor both local isometries into the actual state vector. -/
def isometricState (V : Matrix R H ℂ) (W : Matrix S K ℂ) (ψ : H × K → ℂ) :
    R × S → ℂ := (V ⊗ₖ W) *ᵥ ψ

theorem isometricTensor_isometry (V : Matrix R H ℂ) (W : Matrix S K ℂ)
    (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) :
    (V ⊗ₖ W)ᴴ * (V ⊗ₖ W) = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    hV, hW, Matrix.one_kronecker_one]

theorem isometricState_unit (V : Matrix R H ℂ) (W : Matrix S K ℂ)
    (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1)
    (ψ : H × K → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    star (isometricState V W ψ) ⬝ᵥ isometricState V W ψ = 1 := by
  rw [isometricState, star_mulVec_dotProduct,
    isometricTensor_isometry V W hV hW, Matrix.one_mulVec, hψ]

/-- Local completion leaves every individual Born probability unchanged. -/
theorem bornProb_isometricState (V : Matrix R H ℂ) (W : Matrix S K ℂ)
    (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) (ψ : H × K → ℂ)
    (a₀ : A) (b₀ : B) (M : A → Matrix H H ℂ) (N : B → Matrix K K ℂ)
    (a : A) (b : B) :
    bornProb (isometricState V W ψ)
      (isometricEffect V a₀ M a) (isometricEffect W b₀ N b) =
        bornProb ψ (M a) (N b) := by
  rw [bornProb, bornProb, isometricState, dotProduct_mulVec_conj]
  congr 2
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, isometricEffect_compress V hV,
    isometricEffect_compress W hW]

/-- Every game value is exactly preserved by the concrete transported PVMs. -/
theorem povmValue_isometricState (G : Game X Y A B)
    (V : Matrix R H ℂ) (W : Matrix S K ℂ) (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1)
    (ψ : H × K → ℂ) (a₀ : A) (b₀ : B)
    (MA : X → POVM A H) (MB : Y → POVM B K)
    (hMA : ∀ x, IsPVM (fun a => ((MA x).mats a).val))
    (hMB : ∀ y, IsPVM (fun b => ((MB y).mats b).val)) :
    povmValue G (isometricState V W ψ)
      (fun x => isometricPOVM V hV a₀ (MA x) (hMA x))
      (fun y => isometricPOVM W hW b₀ (MB y) (hMB y)) = povmValue G ψ MA MB := by
  unfold povmValue condWin
  simp only [isometricPOVM_mats, bornProb_isometricState V W hV hW]

/-- Alice's same intertwining identity after any answer projection. -/
theorem isometricState_map_alice_deviation {C : Type*} [Fintype C]
    (V : Matrix R H ℂ) (W : Matrix S K ℂ) (hV : Vᴴ * V = 1)
    (ψ : H × K → ℂ) (a₀ : A) (M : POVM A H)
    (hM : IsPVM (fun a => (M.mats a).val)) (f : A → C) (c : C)
    (T : Matrix R R ℂ) :
    aOp ((((isometricPOVM V hV a₀ M hM).map f).mats c).val - T) *ᵥ
        isometricState V W ψ =
      ((V * ((M.map f).mats c).val - T * V) ⊗ₖ W) *ᵥ ψ := by
  rw [isometricState, Matrix.mulVec_mulVec, aOp, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.sub_mul, isometricPOVM_map_intertwine V hV]

/-- Bob's same intertwining identity after any answer projection. -/
theorem isometricState_map_bob_deviation {C : Type*} [Fintype C]
    (V : Matrix R H ℂ) (W : Matrix S K ℂ) (hW : Wᴴ * W = 1)
    (ψ : H × K → ℂ) (b₀ : B) (N : POVM B K)
    (hN : IsPVM (fun b => (N.mats b).val)) (f : B → C) (c : C)
    (T : Matrix S S ℂ) :
    bOp ((((isometricPOVM W hW b₀ N hN).map f).mats c).val - T) *ᵥ
        isometricState V W ψ =
      (V ⊗ₖ (W * ((N.map f).mats c).val - T * W)) *ᵥ ψ := by
  rw [isometricState, Matrix.mulVec_mulVec, bOp, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.sub_mul, isometricPOVM_map_intertwine W hW]

end Bipartite
end MIPRE.Introspection
end

end


