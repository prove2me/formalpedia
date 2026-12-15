-- Prove2me | Definitions.hex_44.hex_a4.Def_NCTBatch157
-- name    : NCTBatch157
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:33:23.493699+00:00
-- url     : https://prove2.me/theorems/44a45bcb-0a46-5c60-9715-344c5279bdd9
-- title:
--   Projective completions and parsed answer estimates
-- statement:
--   Projective measurements transfer through the isometric extension of the state. Parsing the bit strings recovers the typed answers. The associated bounds control the loss introduced by completion and by the auxiliary checks.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Introspection/ParserAnswers.lean
--   Companion modules in the same revision include MIPRE.Foundations.Introspection.PVMStateTransfer, MIPRE.Foundations.Introspection.IsometricCompletionError, MIPRE.Foundations.Introspection.HidingInductionDilation, MIPRE.Foundations.Introspection.ParserBits, MIPRE.Foundations.Introspection.TypedEstimates.

import Definitions.hex_bc.hex_5f.Def_NCTBatch145
import Definitions.hex_9c.hex_04.Def_NCTBatch082
import Definitions.hex_10.hex_c1.Def_NCTBatch071
import Definitions.hex_aa.hex_c7.Def_NCTBatch115
import Definitions.hex_d9.hex_2a.Def_NCTBatch129
import Definitions.hex_fc.hex_03.Def_NCTBatch127
import Definitions.hex_d7.hex_8e.Def_NCTBatch143
import Definitions.hex_69.hex_43.Def_NCTBatch096
import Definitions.hex_c3.hex_75.Def_NCTBatch051
import Definitions.hex_69.hex_6a.Def_NCTBatch034
import Definitions.hex_7b.hex_30.Def_NCTSof12

/- MIPRE.Foundations.Introspection.PVMStateTransfer -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Transferring projective measurement errors between nearby states

The summed squared distance of two PVMs on a new state is at most twice its
old value plus eight times the squared vector distance. PVM normalization
removes any dependence on the number of outcomes. The state vectors need not
be normalized. Alice and Bob forms expose the estimate in the conventions
used by the extracted Pauli guarantees.

Stated in a model (Phase 4 of `planning/mipco-track.md`): the old state is the model's own, the new
state `φ` is any vector of its Hilbert space, and the model at the new state is `Ψ.withState φ`.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset

section State

variable {𝒞 : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] (Ψ : StateModel 𝒞)
  {C : Type*} [Fintype C]

/-- The identity's state norm is the norm of the state. -/
theorem snorm_one_eq_norm : Ψ.snorm 1 = ‖Ψ.ψ‖ := by
  unfold StateModel.snorm
  rw [map_one]
  rfl

/-- The total squared PVM mass on any vector is its squared norm. -/
theorem sum_pvm_snorm_sq {M : C → 𝒞} (hM : IsPVMIn M) :
    ∑ c, Ψ.snorm (M c) ^ 2 = ‖Ψ.ψ‖ ^ 2 := by
  have h1 : Ψ.qform 1 = ‖Ψ.ψ‖ ^ 2 := by
    rw [← snorm_one_eq_norm, Ψ.snorm_sq_eq_qform, star_one, one_mul]
  simp_rw [Ψ.snorm_sq_eq_qform, hM.star_eq, hM.idem]
  rw [← Ψ.qform_sum, hM.sum_eq_one, h1]

/-- Two PVMs have summed squared difference at most four times the state's
squared norm, without an outcome-count factor. -/
theorem sum_pvm_difference_snorm_sq_le {M R : C → 𝒞} (hM : IsPVMIn M) (hR : IsPVMIn R) :
    ∑ c, Ψ.snorm (M c - R c) ^ 2 ≤ 4 * ‖Ψ.ψ‖ ^ 2 := by
  calc
    _ ≤ ∑ c, (2 * Ψ.snorm (M c) ^ 2 + 2 * Ψ.snorm (R c) ^ 2) := by
      refine sum_le_sum fun c _ => ?_
      have ht := Ψ.snorm_sub_le (M c) (R c)
      have hn := Ψ.snorm_nonneg (M c - R c)
      nlinarith [sq_nonneg (Ψ.snorm (M c) - Ψ.snorm (R c))]
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum,
        sum_pvm_snorm_sq Ψ hM, sum_pvm_snorm_sq Ψ hR]
      ring

/-- A single operator's squared state norm splits with coefficient two when
the state vector changes. -/
theorem snorm_state_sq_le (φ : Ψ.H) (R : 𝒞) :
    (Ψ.withState φ).snorm R ^ 2 ≤
      2 * Ψ.snorm R ^ 2 + 2 * (Ψ.withState (Ψ.ψ - φ)).snorm R ^ 2 := by
  have hs : Ψ.π R φ = Ψ.π R Ψ.ψ - Ψ.π R (Ψ.ψ - φ) := by
    rw [map_sub]
    abel
  have ht : (Ψ.withState φ).snorm R ≤ Ψ.snorm R + (Ψ.withState (Ψ.ψ - φ)).snorm R := by
    rw [StateModel.withState_snorm, StateModel.withState_snorm, hs]
    exact norm_sub_le _ _
  have hn := (Ψ.withState φ).snorm_nonneg R
  nlinarith [sq_nonneg (Ψ.snorm R - (Ψ.withState (Ψ.ψ - φ)).snorm R)]

/-- Transfer the summed squared difference of two projective measurements
to a nearby state. No unit-state assumptions are needed. -/
theorem sum_snorm_state_transfer (φ : Ψ.H) {M R : C → 𝒞} (hM : IsPVMIn M) (hR : IsPVMIn R) :
    ∑ c, (Ψ.withState φ).snorm (M c - R c) ^ 2 ≤
      2 * ∑ c, Ψ.snorm (M c - R c) ^ 2 + 8 * ‖Ψ.ψ - φ‖ ^ 2 := by
  have ht := sum_le_sum (s := (univ : Finset C))
    (fun c _ => snorm_state_sq_le Ψ φ (M c - R c))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at ht
  have hd : ∑ c, (Ψ.withState (Ψ.ψ - φ)).snorm (M c - R c) ^ 2 ≤ 4 * ‖Ψ.ψ - φ‖ ^ 2 :=
    sum_pvm_difference_snorm_sq_le (Ψ.withState (Ψ.ψ - φ)) hM hR
  calc _ ≤ _ := ht
    _ ≤ 2 * ∑ c, Ψ.snorm (M c - R c) ^ 2 + 2 * (4 * ‖Ψ.ψ - φ‖ ^ 2) := by gcongr
    _ = _ := by ring

end State

section Bipartite

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] (Ψ : BipartiteModel 𝒞 𝒜 ℬ)
  {C : Type*} [Fintype C]

/-- Alice's local PVM error transfers between arbitrary vectors. -/
theorem sum_stateSqNorm_state_transfer (φ : Ψ.H) {M R : C → 𝒜} (hM : IsPVMIn M)
    (hR : IsPVMIn R) :
    ∑ c, (Ψ.withState φ).stateSqNorm (M c - R c) ≤
      2 * ∑ c, Ψ.stateSqNorm (M c - R c) + 8 * ‖Ψ.ψ - φ‖ ^ 2 := by
  have h := sum_snorm_state_transfer Ψ.toStateModel φ (hM.map Ψ.πA) (hR.map Ψ.πA)
  simp only [← map_sub] at h
  exact h

/-- Transfer a bounded Alice PVM approximation to the extracted state. -/
theorem sum_stateSqNorm_state_transfer_le (φ : Ψ.H) {M R : C → 𝒜} (hM : IsPVMIn M)
    (hR : IsPVMIn R) {δ η : ℝ} (hδ : ∑ c, Ψ.stateSqNorm (M c - R c) ≤ δ)
    (hdist : ‖Ψ.ψ - φ‖ ^ 2 ≤ η) :
    ∑ c, (Ψ.withState φ).stateSqNorm (M c - R c) ≤ 2 * δ + 8 * η := by
  have ht := sum_stateSqNorm_state_transfer Ψ φ hM hR
  linarith

/-- Bob's local PVM error transfers with the same constants. -/
theorem sum_bob_snorm_state_transfer (φ : Ψ.H) {M R : C → ℬ} (hM : IsPVMIn M)
    (hR : IsPVMIn R) :
    ∑ c, (Ψ.withState φ).snorm (Ψ.πB (M c - R c)) ^ 2 ≤
      2 * ∑ c, Ψ.snorm (Ψ.πB (M c - R c)) ^ 2 + 8 * ‖Ψ.ψ - φ‖ ^ 2 := by
  have h := sum_snorm_state_transfer Ψ.toStateModel φ (hM.map Ψ.πB) (hR.map Ψ.πB)
  simp only [← map_sub] at h
  exact h

/-- Transfer a bounded Bob PVM approximation to the extracted state. -/
theorem sum_bob_snorm_state_transfer_le (φ : Ψ.H) {M R : C → ℬ} (hM : IsPVMIn M)
    (hR : IsPVMIn R) {δ η : ℝ} (hδ : ∑ c, Ψ.snorm (Ψ.πB (M c - R c)) ^ 2 ≤ δ)
    (hdist : ‖Ψ.ψ - φ‖ ^ 2 ≤ η) :
    ∑ c, (Ψ.withState φ).snorm (Ψ.πB (M c - R c)) ^ 2 ≤ 2 * δ + 8 * η := by
  have ht := sum_bob_snorm_state_transfer Ψ φ hM hR
  linarith

end Bipartite
end MIPRE.Introspection

end
end

/- MIPRE.Foundations.Introspection.IsometricCompletionError -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # The cost of completing isometric image measurements

The extracted ideal state need not lie exactly in the isometries' images.
Its image-complement mass is bounded by its squared distance to the actual
embedded state. Completing an image PVM at one outcome therefore adds only
a dimension-independent error, even when primitive estimates are stated on
the ideal state.

Stated for a local isometry `Φ : LocalIsometry M M'` of bipartite models (Phase 4 of
`planning/mipco-track.md`): the ideal state is the target's state `M'.ψ`, the embedded state is
`Φ.W M.ψ`, the image of an operator is `Φ.ΦA`, its complement `1 - Φ.ΦA 1`, and the completed
measurement is the transport `Φ.transportOpA` (`MIPRE/Foundations/LocalIsometry.lean`).
-/

noncomputable section
namespace MIPRE.Introspection
open Finset Classical
set_option linter.unusedSectionVars false

section General

variable {𝒞 : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] (Ψ : StateModel 𝒞)

/-- A projection annihilating one vector has at most the squared vector
distance as its mass on the state. Normalization is not required. -/
theorem projector_mass_le_state_distance (v : Ψ.H) (C : 𝒞) (hC : star C = C) (hCC : C * C = C)
    (hz : Ψ.π C v = 0) : Ψ.snorm C ^ 2 ≤ ‖v - Ψ.ψ‖ ^ 2 := by
  have hb := Ψ.bnd_one_of_isStarProjection ⟨hCC, hC⟩
  have he : Ψ.π C (Ψ.ψ - v) = Ψ.π C Ψ.ψ := by rw [map_sub, hz, sub_zero]
  have hn := hb (Ψ.ψ - v)
  rw [he, one_mul, norm_sub_rev] at hn
  exact sq_le_sq₀ (Ψ.snorm_nonneg C) (norm_nonneg _) |>.mpr hn

end General

variable {𝒞 𝒜 ℬ 𝒞' 𝒜' ℬ' : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [Ring 𝒞'] [StarRing 𝒞'] [Algebra ℂ 𝒞']
  [Ring 𝒜'] [StarRing 𝒜'] [Algebra ℂ 𝒜'] [Ring ℬ'] [StarRing ℬ'] [Algebra ℂ ℬ']
  {M : BipartiteModel 𝒞 𝒜 ℬ} {M' : BipartiteModel 𝒞' 𝒜' ℬ'}
  (Φ : BipartiteModel.LocalIsometry M M')

section Coarse

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [PartialOrder 𝒜] [StarOrderedRing 𝒜] [PartialOrder 𝒜'] [StarOrderedRing 𝒜']

/-- Coarse-graining a completed image measurement is the image of the
coarse-graining, with the same complement placed at the mapped default. -/
theorem transportA_map_op (a₀ : A) (P : POVMIn A 𝒜) (hP : IsPVMIn P.op) (f : A → B) (b : B) :
    ((Φ.transportA a₀ P hP).map f).op b = Φ.transportOpA (f a₀) (P.map f).op b := by
  rw [POVMIn.map_op]
  simp only [BipartiteModel.LocalIsometry.transportA_op,
    BipartiteModel.LocalIsometry.transportOpA, sum_add_distrib]
  rw [← map_sum, ← POVMIn.map_op]
  congr 1
  simp only [sum_ite_eq', mem_filter, mem_univ, true_and]
  by_cases h : f a₀ = b
  · subst b
    simp
  · simp [h, Ne.symm h]

end Coarse

theorem isometricComplement_alice_mass :
    M'.snorm (M'.πA (1 - Φ.ΦA 1)) ^ 2 ≤ ‖Φ.W M.ψ - M'.ψ‖ ^ 2 := by
  apply projector_mass_le_state_distance M'.toStateModel (Φ.W M.ψ)
  · rw [← map_star, Φ.star_compl_ΦA_one]
  · rw [← map_mul, Φ.compl_ΦA_one_mul_self]
  · exact Φ.π_πA_compl M.ψ

theorem isometricComplement_bob_mass :
    M'.snorm (M'.πB (1 - Φ.ΦB 1)) ^ 2 ≤ ‖Φ.W M.ψ - M'.ψ‖ ^ 2 :=
  isometricComplement_alice_mass Φ.swap

/-- Exactly one outcome receives the image complement. -/
theorem isometricEffect_alice_completion_error {A : Type*} [Fintype A] [DecidableEq A] (a₀ : A)
    (P : A → 𝒜) :
    (∑ a, M'.snorm (M'.πA (Φ.transportOpA a₀ P a - Φ.ΦA (P a))) ^ 2) =
      M'.snorm (M'.πA (1 - Φ.ΦA 1)) ^ 2 := by
  have he (a : A) : Φ.transportOpA a₀ P a - Φ.ΦA (P a) = if a = a₀ then 1 - Φ.ΦA 1 else 0 := by
    simp only [BipartiteModel.LocalIsometry.transportOpA, add_sub_cancel_left]
  simp_rw [he]
  rw [Finset.sum_eq_single a₀]
  · simp
  · intro a _ h
    simp [h, map_zero, M'.snorm_zero]
  · simp

/-- Primitive ideal-state image estimates survive completing the measurement
to a normalized PVM, with no factor for the number of outcomes. -/
theorem isometricEffect_alice_error_le {A : Type*} [Fintype A] [DecidableEq A] (a₀ : A)
    (P : A → 𝒜) (Q : A → 𝒜') {δ η : ℝ}
    (hδ : ∑ a, M'.snorm (M'.πA (Φ.ΦA (P a) - Q a)) ^ 2 ≤ δ)
    (hη : ‖Φ.W M.ψ - M'.ψ‖ ^ 2 ≤ η) :
    ∑ a, M'.snorm (M'.πA (Φ.transportOpA a₀ P a - Q a)) ^ 2 ≤ 2 * δ + 2 * η := by
  have h := M'.sum_snorm_sq_triangle univ (fun a => M'.πA (Φ.transportOpA a₀ P a))
    (fun a => M'.πA (Φ.ΦA (P a))) (fun a => M'.πA (Q a))
  simp_rw [← map_sub] at h
  rw [isometricEffect_alice_completion_error] at h
  have hc := (isometricComplement_alice_mass Φ).trans hη
  linarith

theorem isometricEffect_bob_error_le {B : Type*} [Fintype B] [DecidableEq B] (b₀ : B)
    (Q : B → ℬ) (R : B → ℬ') {δ η : ℝ}
    (hδ : ∑ b, M'.snorm (M'.πB (Φ.ΦB (Q b) - R b)) ^ 2 ≤ δ)
    (hη : ‖Φ.W M.ψ - M'.ψ‖ ^ 2 ≤ η) :
    ∑ b, M'.snorm (M'.πB (Φ.swap.transportOpA b₀ Q b - R b)) ^ 2 ≤ 2 * δ + 2 * η :=
  isometricEffect_alice_error_le Φ.swap b₀ Q R hδ hη

end MIPRE.Introspection
end

end

/- MIPRE.Foundations.Introspection.HidingInductionDilation -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Projectivizing a conditional residual measurement

One fixed ancilla is added on the residual side of every prefix. The prefix
projectors are unchanged. Squared distance to the old projective measurement
costs `2 sqrt(delta)`; a dilation does not in general preserve that distance.

In a bipartite model (Phase 4 of `planning/mipco-track.md`): the ancilla is the first player's
one-sided extension `Ψ.expandA t₀` (`MIPRE/Foundations/AncillaDilation.lean`), an old operator
`m` becomes `m ⊗ 1`, and the dilation of the residual POVMs is `MIPRE.exists_pvm_dilation`, in
the first player's algebra and against the fixed basis vector `t₀ = inl (a₀, 0)` of the ancilla
`DilationAncilla A K`, the number `K` of Kraus terms depending on the POVMs.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Matrix Classical

set_option linter.unusedSectionVars false

section Distance

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] (Ψ : BipartiteModel 𝒞 𝒜 ℬ)
  {A T : Type*} [Fintype A] [DecidableEq A] [Fintype T] [DecidableEq T]

/-- Extending an old operator by identity preserves its state norm exactly. -/
theorem stateSqNorm_expandA_diagonal (t₀ : T) (m : 𝒜) :
    (Ψ.expandA t₀).stateSqNorm (diagonal fun _ => m) = Ψ.stateSqNorm m :=
  BipartiteModel.LocalIsometry.stateSqNorm_of_W_ψ (Ψ.inertA_W_ψ t₀) m

/-- The first player's quadratic form on the one-sided extension is that of the `(t₀, t₀)`
entry. -/
theorem qform_πA_expandA (t₀ : T) (X : Matrix T T 𝒜) :
    (Ψ.expandA t₀).qform ((Ψ.expandA t₀).πA X) = Ψ.qform (Ψ.πA (X t₀ t₀)) := by
  rw [BipartiteModel.qform_expandA, BipartiteModel.expandA_πA, map_apply]

/-- A fixed-state projective dilation remains close to an old PVM. The bound
is uniform over every dilation with the displayed compression identity. -/
theorem dilated_pvm_distance (hΨ : ‖Ψ.ψ‖ = 1) (t₀ : T)
    (M R : A → 𝒜) (P : A → Matrix T T 𝒜) (hM : IsPVMIn M) (hP : IsPVMIn P)
    (hk : ∀ a, P a t₀ t₀ = R a)
    {δ : ℝ} (hd : ∑ a, Ψ.stateSqNorm (M a - R a) ≤ δ) :
    (∑ a, (Ψ.expandA t₀).stateSqNorm ((diagonal fun _ => M a) - P a)) ≤ 2 * Real.sqrt δ := by
  let q : 𝒜 → ℝ := fun x => Ψ.qform (Ψ.πA x)
  have hq_sub (x y : 𝒜) : q (x - y) = q x - q y := by
    simp only [q, map_sub, Ψ.qform_sub]
  have hq_add (x y : 𝒜) : q (x + y) = q x + q y := by
    simp only [q, map_add, Ψ.qform_add]
  have hq_sum (f : A → 𝒜) : q (∑ a, f a) = ∑ a, q (f a) := by
    simp only [q, map_sum, Ψ.qform_sum]
  have hsumR : ∑ a, R a = 1 := by
    have h := congrFun (congrFun hP.sum_eq_one t₀) t₀
    rw [Matrix.sum_apply, one_apply_eq] at h
    simpa only [hk] using h
  have hRsa a : star (R a) = R a := by
    rw [← hk, ← Matrix.star_apply, hP.star_eq]
  have hexp a : (Ψ.expandA t₀).stateSqNorm ((diagonal fun _ => M a) - P a) =
      q (M a) + q (R a) - 2 * q (M a * R a) := by
    have hsym : q (R a * M a) = q (M a * R a) := by
      simp only [q]
      rw [← Ψ.qform_star, ← map_star, star_mul, hM.star_eq, hRsa]
    have hD : star (diagonal fun _ : T => M a) = diagonal fun _ => M a := by
      rw [star_eq_conjTranspose, diagonal_conjTranspose, Pi.star_def]
      simp only [hM.star_eq]
    rw [BipartiteModel.stateSqNorm_eq, qform_πA_expandA, star_sub, hD, hP.star_eq, sub_mul,
      mul_sub, mul_sub, hP.idem]
    have e1 : ((diagonal fun _ : T => M a) * (diagonal fun _ : T => M a) : Matrix T T 𝒜) t₀ t₀ =
        M a := by
      rw [diagonal_mul_diagonal, diagonal_apply_eq, hM.idem]
    have e2 : ((diagonal fun _ : T => M a) * P a : Matrix T T 𝒜) t₀ t₀ = M a * R a := by
      rw [diagonal_mul, hk]
    have e3 : (P a * (diagonal fun _ : T => M a) : Matrix T T 𝒜) t₀ t₀ = R a * M a := by
      rw [mul_diagonal, hk]
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply, e1, e2, e3, hk]
    show q (M a - M a * R a - (R a * M a - R a)) = _
    rw [hq_sub, hq_sub, hq_sub, hsym]
    ring
  have hsum : (∑ a, (Ψ.expandA t₀).stateSqNorm ((diagonal fun _ => M a) - P a)) =
      2 * ∑ a, q (M a * (M a - R a)) := by
    simp_rw [hexp, mul_sub, hM.idem, hq_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, ← hq_sum, ← hq_sum, hM.sum_eq_one, hsumR]
    ring
  have hmass : (∑ a, Ψ.snorm (Ψ.πA (M a)) ^ 2) = 1 := by
    simp_rw [Ψ.snorm_sq_eq_qform, ← map_star, ← map_mul, hM.star_eq, hM.idem]
    rw [← Ψ.qform_sum, ← map_sum, hM.sum_eq_one, map_one, Ψ.qform_one hΨ]
  have hcs := abs_sum_qform_mul_le Ψ.toStateModel univ
    (fun a => Ψ.πA (M a)) (fun a => Ψ.πA (M a - R a))
    (fun a => by rw [← map_star, hM.star_eq])
  rw [hmass, Real.sqrt_one, one_mul] at hcs
  simp only [← map_mul] at hcs
  have hδ : (∑ a, Ψ.snorm (Ψ.πA (M a - R a)) ^ 2) ≤ δ := hd
  rw [hsum]
  exact mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (hcs.trans (Real.sqrt_le_sqrt hδ))) (by norm_num)

end Distance

section Conditional

variable {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] [StarModule ℂ 𝒜]
  {I Y A T : Type*} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
  [Fintype A] [DecidableEq A] [Fintype T] [DecidableEq T]

/-- The joint operator: the prefix projector of the register times the dilated residual
operator, with the fresh ancilla outermost, as the one-sided extension carries it. -/
def conditionalDilationOp (Z : Y → Matrix I I ℂ) (P : Y → A → Matrix T T 𝒜) (p : Y × A) :
    Matrix T T (Matrix I I 𝒜) :=
  (P p.1 p.2).map fun x => smulKron x (Z p.1)

/-- Conditional projective residual measurements keep the joint measurement
projective while leaving every prefix projector untouched. -/
theorem conditionalDilationOp_isPVM (Z : Y → Matrix I I ℂ) (hZ : IsPVM Z)
    (P : Y → A → Matrix T T 𝒜) (hP : ∀ y, IsPVMIn (P y)) :
    IsPVMIn (conditionalDilationOp Z P) := by
  have hmul (y : Y) (X X' : Matrix T T 𝒜) :
      (X * X').map (fun x => smulKron x (Z y)) =
        X.map (fun x => smulKron x (Z y)) * X'.map (fun x => smulKron x (Z y)) := by
    ext t t'
    simp only [map_apply, Matrix.mul_apply, smulKron_mul, hZ.idem, ← smulKron_sum_left]
  have hmul' {y y' : Y} (hy : y ≠ y') (X X' : Matrix T T 𝒜) :
      X.map (fun x => smulKron x (Z y)) * X'.map (fun x => smulKron x (Z y')) = 0 := by
    ext t t'
    simp only [map_apply, Matrix.mul_apply, smulKron_mul, hZ.toIn.orthogonal hy,
      smulKron_zero_right, Finset.sum_const_zero, Matrix.zero_apply]
  refine ⟨fun p => ?_, fun p => ?_, ?_, fun {p p'} hpp' => ?_⟩
  · have hf (x : 𝒜) : smulKron (star x) (Z p.1) = star (smulKron x (Z p.1)) := by
      rw [star_smulKron, ← star_eq_conjTranspose, hZ.toIn.star_eq]
    show star ((P p.1 p.2).map fun x => smulKron x (Z p.1)) =
      (P p.1 p.2).map fun x => smulKron x (Z p.1)
    rw [star_eq_conjTranspose, ← conjTranspose_map (fun x => smulKron x (Z p.1)) hf,
      ← star_eq_conjTranspose,
      (hP p.1).star_eq]
  · rw [conditionalDilationOp, ← hmul, (hP p.1).idem]
  · rw [Fintype.sum_prod_type]
    have h1 (y : Y) : ∑ a, conditionalDilationOp Z P (y, a) =
        (1 : Matrix T T 𝒜).map fun x => smulKron x (Z y) := by
      rw [← (hP y).sum_eq_one]
      ext t t' : 2
      simp only [conditionalDilationOp, Matrix.sum_apply, map_apply, smulKron_sum_left]
    simp_rw [h1]
    ext t t' : 2
    rw [Matrix.sum_apply]
    simp only [map_apply]
    by_cases h : t = t'
    · subst h
      simp only [one_apply_eq]
      rw [← smulKron_sum_right, hZ.sum_eq_one, smulKron_one_one]
    · simp only [one_apply_ne h, smulKron_zero_left, Finset.sum_const_zero]
  · by_cases hy : p.1 = p'.1
    · have ha : p.2 ≠ p'.2 := fun ha => hpp' (Prod.ext hy ha)
      rw [conditionalDilationOp, conditionalDilationOp, ← hy, ← hmul, (hP p.1).orthogonal ha]
      ext t t'
      simp only [map_apply, Matrix.zero_apply, smulKron_zero_left]
    · exact hmul' hy _ _

/-- The full conditional dilation compresses to the desired prefix times residual POVM, using the
same fixed vector for every prefix and outcome. -/
theorem conditionalDilationOp_compress (t₀ : T) (Z : Y → Matrix I I ℂ)
    (P : Y → A → Matrix T T 𝒜) (R : Y → A → 𝒜) (hk : ∀ y a, P y a t₀ t₀ = R y a)
    (p : Y × A) : conditionalDilationOp Z P p t₀ t₀ = smulKron (R p.1 p.2) (Z p.1) := by
  rw [conditionalDilationOp, map_apply, hk]

variable {𝒞 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]

/-- The conditional product form has exactly the original outcome
probabilities against every measurement on the other party. -/
theorem conditionalDilationOp_born (Ψ : BipartiteModel 𝒞 (Matrix I I 𝒜) ℬ) (t₀ : T)
    (Z : Y → Matrix I I ℂ) (P : Y → A → Matrix T T 𝒜) (R : Y → A → 𝒜)
    (hk : ∀ y a, P y a t₀ t₀ = R y a) (p : Y × A) (b : ℬ) :
    (Ψ.expandA t₀).bornProb (conditionalDilationOp Z P p) b =
      Ψ.bornProb (smulKron (R p.1 p.2) (Z p.1)) b := by
  rw [BipartiteModel.bornProb_expandA, conditionalDilationOp_compress t₀ Z P R hk]

variable {J : Type*} [Fintype J] [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜]

/-- **Common-ancilla conditional projectivization.** All residual POVMs in a
question/prefix family are dilated with one fixed ancilla state. The resulting
joint PVMs retain the displayed prefix projectors and are quantitatively close
to the old projective family on the one extended state. -/
theorem exists_conditional_projective_dilation
    (Ψ : BipartiteModel 𝒞 (Matrix I I 𝒜) ℬ) (hΨ : ‖Ψ.ψ‖ = 1) (a₀ : A)
    (D : J → ℝ) (hD0 : ∀ j, 0 ≤ D j) (hD1 : ∑ j, D j = 1)
    (Z : J → Y → Matrix I I ℂ) (hZ : ∀ j, IsPVM (Z j))
    (Q : J → Y → POVMIn A 𝒜)
    (M : J → Y × A → Matrix I I 𝒜) (hM : ∀ j, IsPVMIn (M j))
    {δ : ℝ} (hd : ∑ j, D j * ∑ p : Y × A,
      Ψ.stateSqNorm (M j p - smulKron ((Q j p.1).op p.2) (Z j p.1)) ≤ δ) :
    ∃ K : ℕ, ∃ P : J → Y → A → Matrix (DilationAncilla A K) (DilationAncilla A K) 𝒜,
      (∀ j y, IsPVMIn (P j y)) ∧
      (∀ j y a, P j y a (Sum.inl (a₀, 0)) (Sum.inl (a₀, 0)) = (Q j y).op a) ∧
      (∀ j, IsPVMIn (conditionalDilationOp (Z j) (P j))) ∧
      (∀ j p, conditionalDilationOp (Z j) (P j) p (Sum.inl (a₀, 0)) (Sum.inl (a₀, 0)) =
        smulKron ((Q j p.1).op p.2) (Z j p.1)) ∧
      (∑ j, D j * ∑ p : Y × A, (Ψ.expandA (Sum.inl (a₀, 0) : DilationAncilla A K)).stateSqNorm
        ((diagonal fun _ => M j p) - conditionalDilationOp (Z j) (P j) p)) ≤
          2 * Real.sqrt δ := by
  obtain ⟨K, P, hP, hk⟩ := exists_pvm_dilation (fun jy : J × Y => Q jy.1 jy.2) a₀
  let P' j y a := P (j, y) a
  have hP' j y : IsPVMIn (P' j y) := hP (j, y)
  have hjoint j := conditionalDilationOp_isPVM (Z j) (hZ j) (P' j) (hP' j)
  have hcompress j p := conditionalDilationOp_compress (Sum.inl (a₀, 0)) (Z j) (P' j)
    (fun y a => (Q j y).op a) (fun y a => hk (j, y) a) p
  refine ⟨K, P', hP', fun j y a => hk (j, y) a, hjoint, hcompress, ?_⟩
  let err j := ∑ p : Y × A, Ψ.stateSqNorm (M j p - smulKron ((Q j p.1).op p.2) (Z j p.1))
  have herr j : 0 ≤ err j := Finset.sum_nonneg fun _ _ => Ψ.stateSqNorm_nonneg _
  have hpoint j := dilated_pvm_distance Ψ hΨ (Sum.inl (a₀, 0) : DilationAncilla A K) (M j)
    (fun p => smulKron ((Q j p.1).op p.2) (Z j p.1)) (conditionalDilationOp (Z j) (P' j))
    (hM j) (hjoint j) (hcompress j) (δ := err j) le_rfl
  calc
    _ ≤ ∑ j, D j * (2 * Real.sqrt (err j)) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hpoint j) (hD0 j)
    _ = 2 * ∑ j, D j * Real.sqrt (err j) := by
      simp only [mul_left_comm (b := (2 : ℝ)), ← Finset.mul_sum]
    _ ≤ 2 * Real.sqrt δ := mul_le_mul_of_nonneg_left
      ((sum_weighted_sqrt_le D err hD0 hD1 herr).trans (Real.sqrt_le_sqrt hd)) (by norm_num)

end Conditional

section Varying

variable {J A : Type*} [Fintype J] [Fintype A] [DecidableEq A]
  {I Y : J → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
  {𝒞 𝒜 ℬ : J → Type*} [∀ j, Ring (𝒞 j)] [∀ j, StarRing (𝒞 j)] [∀ j, Algebra ℂ (𝒞 j)]
  [∀ j, Ring (𝒜 j)] [∀ j, StarRing (𝒜 j)] [∀ j, Algebra ℂ (𝒜 j)] [∀ j, StarModule ℂ (𝒜 j)]
  [∀ j, PartialOrder (𝒜 j)] [∀ j, StarOrderedRing (𝒜 j)] [∀ j, StarProper (𝒜 j)]
  [∀ j, Ring (ℬ j)] [∀ j, StarRing (ℬ j)] [∀ j, Algebra ℂ (ℬ j)]

/-- **Conditional projectivization with varying local registers.** The prefix,
residual and other-party carriers may all depend on the conditioned question, and so may the
models. Each question gets one fixed ancilla state, common to all its prefixes; its number of
Kraus terms depends on the question. -/
theorem exists_varying_conditional_projective_dilation
    (Ψ : (j : J) → BipartiteModel (𝒞 j) (Matrix (I j) (I j) (𝒜 j)) (ℬ j))
    (hΨ : ∀ j, ‖(Ψ j).ψ‖ = 1) (a₀ : A)
    (D : J → ℝ) (hD0 : ∀ j, 0 ≤ D j) (hD1 : ∑ j, D j = 1)
    (Z : (j : J) → Y j → Matrix (I j) (I j) ℂ) (hZ : ∀ j, IsPVM (Z j))
    (Q : (j : J) → Y j → POVMIn A (𝒜 j))
    (M : (j : J) → Y j × A → Matrix (I j) (I j) (𝒜 j)) (hM : ∀ j, IsPVMIn (M j))
    {δ : ℝ} (hd : ∑ j, D j * ∑ p : Y j × A,
      (Ψ j).stateSqNorm (M j p - smulKron ((Q j p.1).op p.2) (Z j p.1)) ≤ δ) :
    ∃ K : J → ℕ, ∃ P : (j : J) → Y j → A →
        Matrix (DilationAncilla A (K j)) (DilationAncilla A (K j)) (𝒜 j),
      (∀ j y, IsPVMIn (P j y)) ∧
      (∀ j y a, P j y a (Sum.inl (a₀, 0)) (Sum.inl (a₀, 0)) = (Q j y).op a) ∧
      (∀ j, IsPVMIn (conditionalDilationOp (Z j) (P j))) ∧
      (∀ j p, conditionalDilationOp (Z j) (P j) p (Sum.inl (a₀, 0)) (Sum.inl (a₀, 0)) =
        smulKron ((Q j p.1).op p.2) (Z j p.1)) ∧
      (∑ j, D j * ∑ p : Y j × A,
        ((Ψ j).expandA (Sum.inl (a₀, 0) : DilationAncilla A (K j))).stateSqNorm
          ((diagonal fun _ => M j p) - conditionalDilationOp (Z j) (P j) p)) ≤
        2 * Real.sqrt δ := by
  let err j := ∑ p : Y j × A,
    (Ψ j).stateSqNorm (M j p - smulKron ((Q j p.1).op p.2) (Z j p.1))
  have herr j : 0 ≤ err j := Finset.sum_nonneg fun _ _ => (Ψ j).stateSqNorm_nonneg _
  have hlocal j : ∃ K : ℕ, ∃ P : Y j → A →
      Matrix (DilationAncilla A K) (DilationAncilla A K) (𝒜 j),
      (∀ y, IsPVMIn (P y)) ∧
      (∀ y a, P y a (Sum.inl (a₀, 0)) (Sum.inl (a₀, 0)) = (Q j y).op a) ∧
      IsPVMIn (conditionalDilationOp (Z j) P) ∧
      (∀ p, conditionalDilationOp (Z j) P p (Sum.inl (a₀, 0)) (Sum.inl (a₀, 0)) =
        smulKron ((Q j p.1).op p.2) (Z j p.1)) ∧
      (∑ p : Y j × A, ((Ψ j).expandA (Sum.inl (a₀, 0) : DilationAncilla A K)).stateSqNorm
        ((diagonal fun _ => M j p) - conditionalDilationOp (Z j) P p)) ≤
          2 * Real.sqrt (err j) := by
    obtain ⟨K, P, hp, hk, hjoint, hfull, hdist⟩ :=
      exists_conditional_projective_dilation (J := Unit) (Ψ j) (hΨ j) a₀
        (fun _ => 1) (fun _ => zero_le_one) (by simp)
        (fun _ => Z j) (fun _ => hZ j) (fun _ => Q j)
        (fun _ => M j) (fun _ => hM j) (δ := err j) (by simp [err])
    refine ⟨K, P (), hp (), hk (), hjoint (), hfull (), ?_⟩
    simpa only [Fintype.sum_unique, one_mul] using hdist
  choose K P hp hk hjoint hfull hdist using hlocal
  refine ⟨K, P, hp, hk, hjoint, hfull, ?_⟩
  calc
    _ ≤ ∑ j, D j * (2 * Real.sqrt (err j)) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hdist j) (hD0 j)
    _ = 2 * ∑ j, D j * Real.sqrt (err j) := by
      simp only [mul_left_comm (b := (2 : ℝ)), ← Finset.mul_sum]
    _ ≤ 2 * Real.sqrt δ := mul_le_mul_of_nonneg_left
      ((sum_weighted_sqrt_le D err hD0 hD1 herr).trans (Real.sqrt_le_sqrt hd)) (by norm_num)

end Varying

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.ParserBits -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # The paper's binary tuple encoding

These are binary strings inside answers, distinct from ambient `Data` encodings.
Each payload bit `b` is written `false,b`; each field ends in `true,false`.
The polynomial-time candidate reader is deliberately permissive. The answer
parser checks exact re-encoding before using any candidate.
-/

noncomputable section

namespace MIPRE.Introspection.AnswerParser

open Cost Cost.PolyTimeFun Polynomial

def doubleBits : BitStr → BitStr
  | [] => []
  | b :: bs => false :: b :: doubleBits bs

def field (bs : BitStr) : BitStr := doubleBits bs ++ [true, false]

@[simp] theorem doubleBits_length (bs : BitStr) :
    (doubleBits bs).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [doubleBits, ih]; omega

@[simp] theorem field_length (bs : BitStr) : (field bs).length = 2 * bs.length + 2 := by
  simp [field]

/-- A field terminator distinguishes its endpoint from every encoded payload bit. -/
theorem field_append_injective (a b c d : BitStr)
    (h : field a ++ c = field b ++ d) : a = b ∧ c = d := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simpa [field, doubleBits] using h
    | cons bit bs => simp [field, doubleBits] at h
  | cons bit as ih =>
    cases b with
    | nil => simp [field, doubleBits] at h
    | cons bit' bs =>
      simp only [field, doubleBits, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨hab, hcd⟩ := ih bs h.2
      exact ⟨by rw [h.1, hab], hcd⟩

def doubleStep : PolyTimeFun (BitStr × Bool) BitStr :=
  cons snd (cons (const false) fst)

theorem doubleStep_size (s : BitStr) (b : Bool) :
    esize (doubleStep (s, b)) ≤ esize s + (Polynomial.C 6).eval (esize b) := by
  cases b <;> simp [doubleStep] <;> omega

theorem double_fold (bs acc : BitStr) :
    (bs.foldl (fun s b => doubleStep (s, b)) acc).reverse =
      acc.reverse ++ doubleBits bs := by
  induction bs generalizing acc with
  | nil => simp [doubleBits]
  | cons b bs ih =>
    rw [List.foldl_cons, ih]
    simp [doubleStep, doubleBits, List.append_assoc]

/-- An actual ambient polynomial-time implementation of bit doubling. -/
def doubleProg : PolyTimeFun BitStr BitStr :=
  congr (PolyTimeFun.reverse.comp ((foldlAdd doubleStep (Polynomial.C 6) doubleStep_size).comp
    ((PolyTimeFun.id BitStr).pair (const [])))) doubleBits (by
      intro bs
      simpa using double_fold bs [])

@[simp] theorem doubleProg_apply (bs : BitStr) : doubleProg bs = doubleBits bs := rfl

def fieldProg : PolyTimeFun BitStr BitStr :=
  ap₂ append doubleProg (const [true, false])

@[simp] theorem fieldProg_apply (bs : BitStr) : fieldProg bs = field bs := rfl

def readStepFun (s : Bool × BitStr) (b : Bool) : Bool × BitStr :=
  if s.1 then (false, b :: s.2) else (true, s.2)

def readStep : PolyTimeFun ((Bool × BitStr) × Bool) (Bool × BitStr) :=
  PolyTimeFun.ite (fst.comp fst)
    ((const false).pair (cons snd (snd.comp fst)))
    ((const true).pair (snd.comp fst))

theorem readStep_apply (s : Bool × BitStr) (b : Bool) :
    readStep (s, b) = readStepFun s b := by
  rcases s with ⟨p, bs⟩
  cases p <;> simp [readStep, readStepFun, PolyTimeFun.ite_apply]

theorem readStep_size (s : Bool × BitStr) (b : Bool) :
    esize (readStep (s, b)) ≤ esize s + (Polynomial.C 6).eval (esize b) := by
  rcases s with ⟨p, bs⟩
  cases p <;> cases b <;>
    simp [readStep_apply, readStepFun, esize_prod] <;> omega

/-- Read the second bit of each pair, discarding a trailing unmatched bit. -/
def undouble (bs : BitStr) : BitStr :=
  (bs.foldl readStepFun (false, [])).2.reverse

theorem read_double_fold (bs acc : BitStr) :
    (doubleBits bs).foldl readStepFun (false, acc) = (false, bs.reverse ++ acc) := by
  induction bs generalizing acc with
  | nil => simp [doubleBits]
  | cons b bs ih => simp [doubleBits, List.foldl_cons, readStepFun, ih, List.append_assoc]

@[simp] theorem undouble_doubleBits (bs : BitStr) : undouble (doubleBits bs) = bs := by
  simp [undouble, read_double_fold]

def undoubleProg : PolyTimeFun BitStr BitStr :=
  congr (PolyTimeFun.reverse.comp (snd.comp ((foldlAdd readStep (Polynomial.C 6) readStep_size).comp
    ((PolyTimeFun.id BitStr).pair (const (false, [])))))) undouble (by
      intro bs
      simp [undouble, readStep_apply])

@[simp] theorem undoubleProg_apply (bs : BitStr) : undoubleProg bs = undouble bs := rfl

/-- Candidate payload obtained by removing the presumed last delimiter pair. -/
def payload (bs : BitStr) : BitStr := undouble (bs.take (bs.length - 2))

def payloadProg : PolyTimeFun BitStr BitStr :=
  undoubleProg.comp (ap₂ take (PolyTimeFun.id BitStr)
    (length.comp (ap₂ drop (PolyTimeFun.id BitStr) (const (unary 2)))))

@[simp] theorem payloadProg_apply (bs : BitStr) : payloadProg bs = payload bs := by
  simp [payloadProg, payload]

@[simp] theorem payload_field (bs : BitStr) : payload (field bs) = bs := by
  simp only [payload, field_length, Nat.add_sub_cancel]
  rw [← doubleBits_length, field, List.take_left]
  exact undouble_doubleBits bs

end MIPRE.Introspection.AnswerParser

end

end

/- MIPRE.Foundations.Introspection.TypedEstimates -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Auxiliary estimates for the concrete typed introspection game

The uniform ordered-edge law supplies the selection probability. The parsed
sampling predicate supplies the accepted-answer relation, including malformed
constructors, so its estimate has no abstract subtest or probability premise.
The Pauli predicate is passed the actual question contents; constructing that
predicate, and compiling the byte parser, remain separate obligations.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`).
-/

noncomputable section

namespace MIPRE.Introspection.TypedEstimates

open Finset Matrix Classical

variable {PauliType PauliAnswer F ι κ A B C : Type*}
  [Fintype PauliType] [DecidableEq PauliType]
  [Fintype κ] [DecidableEq κ] [Fintype A] [Fintype B] [Fintype C] [DecidableEq C] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]

/-- On any auxiliary edge, the coarsened cross-party distance costs exactly twice
the ordered-edge count times the game's failure. -/
theorem aux_agreement_estimate (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3)
    (D : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      CL.Detyping.Question (QuestionType PauliType ℓ) κ → A → B → Bool)
    (Ψ : BipartiteModel 𝒞 𝒜 ℬ) (hΨ : ‖Ψ.ψ‖ = 1)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ → POVMIn A 𝒜)
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ → POVMIn B ℬ)
    {ε : ℝ} (hfail : 1 - Ψ.povmValue (TypedPresentation.game E X Z ℓ P D) MA MB ≤ ε)
    (t u : AuxType ℓ) (w w' : Bool)
    (hedge : TypeGraph.Adj E X Z (.inr (t, w)) (.inr (u, w')))
    (f : A → C) (g : B → C)
    (hcheck : ∀ a b, D (.inr (t, w), 0) (.inr (u, w'), 0) a b = true → f a = g b) :
    (∑ z, Ψ.xSqNorm (((MA (.inr (t, w), 0)).map f).op z)
      (((MB (.inr (u, w'), 0)).map g).op z)) ≤
        2 * (TypeGraph.edges E X Z ℓ).card * ε := by
  let G := TypedPresentation.game E X Z ℓ P D
  let x : CL.Detyping.Question (QuestionType PauliType ℓ) κ := (.inr (t, w), 0)
  let y : CL.Detyping.Question (QuestionType PauliType ℓ) κ := (.inr (u, w'), 0)
  have hterm := Ψ.sum_mul_condFail_le (G := G) (MA := MA) (MB := MB) hΨ hfail {(x, y)}
  simp only [sum_singleton] at hterm
  change (TypedPresentation.game E X Z ℓ P D).μ (.inr (t, w), 0) (.inr (u, w'), 0) *
    Ψ.condFail G MA MB x y ≤ ε at hterm
  rw [TypedPresentation.mu_aux E X Z P D t u w w' hedge, inv_mul_eq_div] at hterm
  have hc : (0 : ℝ) < (TypeGraph.edges E X Z ℓ).card := by
    exact_mod_cast (TypeGraph.edges_nonempty E X Z ℓ).card_pos
  have hcond := (div_le_iff₀ hc).mp hterm
  have hdist := Ψ.xSqNorm_sum_le_condFail (G := G) (MA := MA) (MB := MB)
    (x := x) (y := y) hΨ f g hcheck
  change _ ≤ 2 * (TypeGraph.edges E X Z ℓ).card * ε
  calc _ ≤ 2 * Ψ.condFail G MA MB x y := hdist
    _ ≤ 2 * (ε * (TypeGraph.edges E X Z ℓ).card) :=
      mul_le_mul_of_nonneg_left hcond (by norm_num)
    _ = _ := by ring

section Parsed

variable [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
  [Fintype PauliAnswer]

/-- Lift the parsed checks to actual typed questions. Only the Pauli test reads
their contents; the auxiliary tests depend on the type labels and answers. -/
def questionCheck (L : Bool → CL.CLFun F ι ℓ) (X Z : PauliType)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
      PauliAnswer → PauliAnswer → Bool)
    (q r : CL.Detyping.Question (QuestionType PauliType ℓ) κ) :
    ParsedAnswer (ι → F) A PauliAnswer → ParsedAnswer (ι → F) A PauliAnswer → Bool :=
  TypedPredicate.check L X Z projectPauli D (fun p s => DP p s q.2 r.2) q.1 r.1

/-- The concrete typed game with the parsed introspection decision predicate. -/
def parsedGame (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
      PauliAnswer → PauliAnswer → Bool) :=
  TypedPresentation.game E X Z ℓ P (questionCheck L X Z projectPauli D DP)

/-- Coarsen an introspection answer, retaining a distinct outcome for malformed answers. -/
def introspectPrefix (L : CL.CLFun F ι ℓ) (k : ℕ) :
    ParsedAnswer (ι → F) A PauliAnswer → Option ((ι → F) × A)
  | .pair y a => some (L.outputPrefix k y, a)
  | _ => none

/-- Coarsen a sampling answer by evaluating the original CL prefix on its sampled seed. -/
def samplePrefix (L : CL.CLFun F ι ℓ) (k : ℕ) :
    ParsedAnswer (ι → F) A PauliAnswer → Option ((ι → F) × A)
  | .pair z a => some ((L.truncate k).eval z, a)
  | _ => none

/-- Every prefix of the actual parsed sampling test has cross-party error at most
`2 |E| ε`, summed over the complete alphabet, including the malformed-answer outcome. -/
theorem sampling_prefix_estimate (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
      PauliAnswer → PauliAnswer → Bool)
    (Ψ : BipartiteModel 𝒞 𝒜 ℬ) (hΨ : ‖Ψ.ψ‖ = 1)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) 𝒜)
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) ℬ)
    {ε : ℝ} (hfail : 1 - Ψ.povmValue (parsedGame E X Z P L projectPauli D DP) MA MB ≤ ε)
    (w : Bool) (hL : (L w).SupportedOn univ) (k : ℕ) :
    (∑ z, Ψ.xSqNorm
      (((MA (QuestionType.introspect w, 0)).map (introspectPrefix (L w) k)).op z)
      (((MB (QuestionType.sample w, 0)).map (samplePrefix (L w) k)).op z)) ≤
        2 * (TypeGraph.edges E X Z ℓ).card * ε := by
  apply aux_agreement_estimate E X Z P (questionCheck L X Z projectPauli D DP) Ψ hΨ MA MB
    hfail .introspect .sample w w
    (TypeGraph.symmetric E X Z _ _ (TypeGraph.adj_sample_introspect E X Z w))
  intro a b h
  have hf := TypedPredicate.check_formats L X Z projectPauli D
    (fun p s => DP p s 0 0) h
  cases a with
  | pauli a => simp [TypedPredicate.fits] at hf
  | read y yp a => simp [TypedPredicate.fits] at hf
  | hide y yp x => simp [TypedPredicate.fits] at hf
  | pair y a =>
    cases b with
    | pauli b => simp [TypedPredicate.fits] at hf
    | read z zp b => simp [TypedPredicate.fits] at hf
    | hide z zp x => simp [TypedPredicate.fits] at hf
    | pair z b =>
      exact congrArg some (TypedPredicate.check_sampling_prefix L X Z projectPauli D
        (fun p s => DP p s 0 0) w hL h k)

/-- The last hiding answer, retaining exactly the data tested against Read. -/
def hidingReadout (L : CL.CLFun F ι ℓ) :
    ParsedAnswer (ι → F) A PauliAnswer → Option ((ι → F) × (ι → F))
  | .hide y yp _ => some (L.outputPrefix (ℓ - 1) y, yp)
  | _ => none

/-- The same tested data from a Read answer. -/
def readingReadout (L : CL.CLFun F ι ℓ) :
    ParsedAnswer (ι → F) A PauliAnswer → Option ((ι → F) × (ι → F))
  | .read y yp _ => some (L.outputPrefix (ℓ - 1) y, yp)
  | _ => none

variable (E : PauliType → PauliType → Bool) (X Z : PauliType)
  (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
  (projectPauli : PauliAnswer → ι → F)
  (D : (ι → F) → (ι → F) → A → A → Bool)
  (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
    PauliAnswer → PauliAnswer → Bool)
  (Ψ : BipartiteModel 𝒞 𝒜 ℬ) (hΨ : ‖Ψ.ψ‖ = 1)
  (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
    POVMIn (ParsedAnswer (ι → F) A PauliAnswer) 𝒜)
  (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
    POVMIn (ParsedAnswer (ι → F) A PauliAnswer) ℬ)
  {ε : ℝ} (hfail : 1 - Ψ.povmValue (parsedGame E X Z P L projectPauli D DP) MA MB ≤ ε)

include hΨ hfail

/-- The concrete last-hiding/Read test bounds the tested coarse measurements,
without a separate accepted-answer or selection-probability assumption. -/
theorem hiding_read_estimate (w : Bool) (k : Fin ℓ) (hk : k.val + 1 = ℓ) :
    (∑ z, Ψ.xSqNorm
      (((MA (QuestionType.hide w k, 0)).map (hidingReadout (L w))).op z)
      (((MB (QuestionType.read w, 0)).map (readingReadout (L w))).op z)) ≤
        2 * (TypeGraph.edges E X Z ℓ).card * ε := by
  apply aux_agreement_estimate E X Z P (questionCheck L X Z projectPauli D DP) Ψ hΨ MA MB
    hfail (.hide k) .read w w (TypeGraph.adj_hide_read E X Z w k hk)
  intro a b h
  have hf := TypedPredicate.check_formats L X Z projectPauli D
    (fun p s => DP p s 0 0) h
  cases a with
  | pauli a => simp [TypedPredicate.fits] at hf
  | pair y a => simp [TypedPredicate.fits] at hf
  | read y yp a => simp [TypedPredicate.fits] at hf
  | hide y yp x =>
    cases b with
    | pauli b => simp [TypedPredicate.fits] at hf
    | pair z b => simp [TypedPredicate.fits] at hf
    | hide z zp t => simp [TypedPredicate.fits] at hf
    | read z zp b =>
      have hc := TypedPredicate.check_hiding_read L X Z projectPauli D
        (fun p s => DP p s 0 0) w k hk h
      exact congrArg some (Prod.ext hc.1 hc.2)

/-- The terminal hiding test and Read consistency loop give a same-party estimate
with loss `8 |E| ε`, after coarse-graining the actual accepted-answer relations. -/
theorem hiding_read_same_side_estimate (w : Bool) (k : Fin ℓ) (hk : k.val + 1 = ℓ) :
    (∑ z, Ψ.stateSqNorm
      ((((MA (QuestionType.hide w k, 0)).map (hidingReadout (L w))).op z) -
        (((MA (QuestionType.read w, 0)).map (readingReadout (L w))).op z))) ≤
          8 * (TypeGraph.edges E X Z ℓ).card * ε := by
  have h₁ := hiding_read_estimate E X Z P L projectPauli D DP Ψ hΨ MA MB hfail w k hk
  have h₂ := aux_agreement_estimate E X Z P (questionCheck L X Z projectPauli D DP)
    Ψ hΨ MA MB hfail .read .read w w (TypeGraph.adj_self E X Z (.inr (.read, w)))
    (readingReadout (L w)) (readingReadout (L w)) (fun a b hab =>
      congrArg (readingReadout (L w))
        (TypedPredicate.check_consistency L X Z projectPauli D (fun p s => DP p s 0 0) hab))
  have htriangle := same_side_via_common_other Ψ
    (fun z => (((MA (QuestionType.hide w k, 0)).map (hidingReadout (L w))).op z))
    (fun z => (((MA (QuestionType.read w, 0)).map (readingReadout (L w))).op z))
    (fun z => (((MB (QuestionType.read w, 0)).map (readingReadout (L w))).op z))
  linarith only [htriangle, h₁, h₂]

end Parsed
end MIPRE.Introspection.TypedEstimates

end

end

/- MIPRE.Foundations.Introspection.HonestCore -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/






section

/-! # The honest Introspect and Sample measurements

These are the concrete measurements from the completeness proof in
`introspection.tex`. Every answer label is retained. Their products vanish on
unrealizable pairs of question labels; source PCC is only used for labels
generated by a common seed.
-/

noncomputable section

namespace MIPRE.Introspection.Honest

open Finset Matrix Classical
open scoped Kronecker
set_option linter.unusedSectionVars false

variable {F ι A : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] {ℓ : ℕ}

/-- The first bit selects Sample rather than Introspect; the second is the original role. -/
abbrev CoreType := Bool × Bool

def coreType {P : Type*} (t : CoreType) : QuestionType P ℓ :=
  .inr ((if t.1 then .sample else .introspect), t.2)

def displayed (L : Bool → CL.CLFun F ι ℓ) (t : CoreType) (z : ι → F) : ι → F :=
  if t.1 then z else (L t.2).eval z

def originalQuestion (L : Bool → CL.CLFun F ι ℓ) (t : CoreType) (y : ι → F) : ι → F :=
  if t.1 then (L t.2).eval y else y

@[simp] theorem originalQuestion_displayed (L : Bool → CL.CLFun F ι ℓ)
    (t : CoreType) (z : ι → F) : originalQuestion L t (displayed L t z) = (L t.2).eval z := by
  cases h : t.1 <;> simp [originalQuestion, displayed, h]

variable (L : Bool → CL.CLFun F ι ℓ) (D : (ι → F) → (ι → F) → A → A → Bool)

abbrev sourceGame := SampledGame.game (L false).eval (L true).eval D

theorem source_mu_pos (z : ι → F) :
    0 < (sourceGame L D).doubled.μ (false, (L false).eval z) (true, (L true).eval z) := by
  change 0 < SampledGame.dist (L false).eval (L true).eval ((L false).eval z) ((L true).eval z)
  rw [SampledGame.dist_eq_card, div_pos_iff_of_pos_right (by exact_mod_cast Fintype.card_pos)]
  simp only [Nat.cast_pos, Finset.card_pos, Finset.nonempty_def, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ⟨z, rfl, rfl⟩

variable (R : SyncStrategy (sourceGame L D).doubled)

theorem source_isPVM (w : Bool) (y : ι → F) : IsPVM (R.P.M (w, y)) where
  isSelfAdjoint a := by rw [← Matrix.star_eq_conjTranspose]; exact R.P.selfAdjoint _ a
  idem a := R.P.projective _ a
  sum_eq_one := R.P.normalized _

theorem source_commute (hR : R.IsPCC) (w v : Bool) (z : ι → F) (a b : A) :
    Commute (R.P.M (w, (L w).eval z) a) (R.P.M (v, (L v).eval z) b) := by
  by_cases hw : w = v
  · subst v
    by_cases hab : a = b
    · subst b; exact Commute.refl _
    · show _ * _ = _ * _
      rw [R.orthogonal _ hab, R.orthogonal _ (Ne.symm hab)]
  · cases w <;> cases v
    · exact False.elim (hw rfl)
    · exact hR _ _ (source_mu_pos L D z) a b
    · exact (hR _ _ (source_mu_pos L D z) b a).symm
    · exact False.elim (hw rfl)

theorem source_reject_zero (hR : R.IsPCC) (hval : R.value = 1)
    (z : ι → F) (a b : A) (hD : D ((L false).eval z) ((L true).eval z) a b = false) :
    R.P.M (false, (L false).eval z) a * R.P.M (true, (L true).eval z) b = 0 := by
  have hc := source_commute L D R hR false true z a b
  apply R.eq_zero_of_trace_re_eq_zero
  · rw [star_mul, R.P.selfAdjoint, R.P.selfAdjoint]
    exact hc.eq.symm
  · rw [mul_assoc, ← mul_assoc (R.P.M (true, (L true).eval z) b), hc.eq.symm,
      mul_assoc (R.P.M (false, (L false).eval z) a), R.P.projective, ← mul_assoc,
      R.P.projective]
  · exact R.re_eq_zero_of_value_eq_one hval (source_mu_pos L D z) hD

/-- The honest conditional readout on the concrete register-auxiliary product: read the question
from the seed, then measure the auxiliary system (`conditionalReadout` in the register model). -/
def kronReadout {I X Y H : Type*} [Fintype I] [DecidableEq I] [DecidableEq X] (f : I → X)
    (P : X → Y → Matrix H H ℂ) (xa : X × Y) : Matrix (I × H) (I × H) ℂ :=
  readout f xa.1 ⊗ₖ P xa.1 xa.2

theorem kronReadout_isPVM {I X Y H : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    [DecidableEq X] [Fintype Y] [Fintype H] [DecidableEq H] (f : I → X)
    (P : X → Y → Matrix H H ℂ) (hP : ∀ x, IsPVM (P x)) : IsPVM (kronReadout f P) where
  isSelfAdjoint xa := by
    rw [kronReadout, Matrix.conjTranspose_kronecker,
      (readout_isPVM f).isSelfAdjoint, (hP xa.1).isSelfAdjoint]
  idem xa := by
    rw [kronReadout, ← Matrix.mul_kronecker_mul, (readout_isPVM f).idem, (hP xa.1).idem]
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp only [kronReadout]
    have hs (x : X) : (∑ a, readout f x ⊗ₖ P x a) = readout f x ⊗ₖ (1 : Matrix H H ℂ) := by
      rw [← kronecker_sum_right, (hP x).sum_eq_one]
    simp_rw [hs]
    rw [← sum_kronecker_left, (readout_isPVM f).sum_eq_one, Matrix.one_kronecker_one]

/-- The actual honest register/auxiliary measurement for each of the four core types. -/
def coreOp (t : CoreType) (ya : (ι → F) × A) :
    Matrix ((ι → F) × Fin R.d) ((ι → F) × Fin R.d) ℂ :=
  kronReadout (displayed L t) (fun y => R.P.M (t.2, originalQuestion L t y)) ya

theorem coreOp_isPVM (t : CoreType) : IsPVM (coreOp L D R t) :=
  kronReadout_isPVM _ _ (fun _ => source_isPVM L D R _ _)

/-- Each seed block contains exactly the original two auxiliary operators.
All impossible claimed labels vanish before any commutation assumption is used. -/
theorem coreOp_mul_apply (t u : CoreType) (ya zb : (ι → F) × A)
    (s s' : ι → F) (i j : Fin R.d) :
    (coreOp L D R t ya * coreOp L D R u zb) (s, i) (s', j) =
      if s = s' ∧ displayed L t s = ya.1 ∧ displayed L u s = zb.1 then
        (R.P.M (t.2, (L t.2).eval s) ya.2 * R.P.M (u.2, (L u.2).eval s) zb.2) i j else 0 := by
  rw [coreOp, coreOp, kronReadout, kronReadout, ← Matrix.mul_kronecker_mul,
    readout, readout, Matrix.diagonal_mul_diagonal]
  by_cases hs : s = s'
  · subst s'
    by_cases ht : displayed L t s = ya.1 <;> by_cases hu : displayed L u s = zb.1
    · simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, ht, hu,
        if_pos, mul_one, one_mul, and_self]
      rw [← ht, ← hu, originalQuestion_displayed, originalQuestion_displayed]
    all_goals simp [Matrix.kroneckerMap_apply, ht, hu]
  · simp [Matrix.kroneckerMap_apply, hs]

/-- The honest core operators commute for every answer label, even labels not
realizable by a common seed. -/
theorem coreOp_commute (hR : R.IsPCC) (t u : CoreType) (ya zb : (ι → F) × A) :
    Commute (coreOp L D R t ya) (coreOp L D R u zb) := by
  show _ * _ = _ * _
  ext ⟨s, i⟩ ⟨s', j⟩
  rw [coreOp_mul_apply, coreOp_mul_apply]
  by_cases h : s = s' ∧ displayed L t s = ya.1 ∧ displayed L u s = zb.1
  · rw [if_pos h, if_pos ⟨h.1, h.2.2, h.2.1⟩]
    exact congrArg (fun M => M i j) (source_commute L D R hR t.2 u.2 s ya.2 zb.2).eq
  · rw [if_neg h, if_neg (by tauto)]

end MIPRE.Introspection.Honest

end
end

/- MIPRE.Foundations.Introspection.HonestAdaptive -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The adaptive honest Read and Hide measurements

The recursion follows the CL presentation itself. At a `cons` node the joint
Z/linear and X/dual-linear measurement is made on the current register. Its Z
outcome selects the continuation on the complementary register. These are
actual projective measurements; no commutation assumption on different
continuations is needed.
-/

noncomputable section

namespace MIPRE.Introspection.Honest

open Finset Matrix Classical Weyl
open scoped Kronecker
set_option linter.unusedSectionVars false

section AdaptiveTensor

variable {I J A B : Type*} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B]

/-- Measure one register and use its outcome to select a measurement of the other. -/
def adaptiveTensor (P : A → Matrix I I ℂ) (Q : A → B → Matrix J J ℂ)
    (ab : A × B) : Matrix (I × J) (I × J) ℂ := P ab.1 ⊗ₖ Q ab.1 ab.2

theorem adaptiveTensor_isPVM (P : A → Matrix I I ℂ) (Q : A → B → Matrix J J ℂ)
    (hP : IsPVM P) (hQ : ∀ a, IsPVM (Q a)) : IsPVM (adaptiveTensor P Q) where
  isSelfAdjoint ab := by
    simp only [adaptiveTensor, Matrix.conjTranspose_kronecker,
      hP.isSelfAdjoint, (hQ _).isSelfAdjoint]
  idem ab := by
    simp only [adaptiveTensor, ← Matrix.mul_kronecker_mul, hP.idem, (hQ _).idem]
  sum_eq_one := by
    simp only [adaptiveTensor, Fintype.sum_prod_type]
    simp_rw [← kronecker_sum_right, (hQ _).sum_eq_one]
    rw [← sum_kronecker_left, hP.sum_eq_one, Matrix.one_kronecker_one]

end AdaptiveTensor

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι]

abbrev ReadLabel (F ι : Type*) := (ι → F) × (ι → F)
abbrev HideLabel (F ι : Type*) := (ι → F) × (ι → F) × (ι → F)

/-- Extend an assignment on an active register by zero to the ambient space. -/
def insertRegister (V : Finset ι) (x : V → F) : ι → F :=
  fun i => if h : i ∈ V then x ⟨i, h⟩ else 0

/-- The honest commuting local Z/linear and X/dual-linear measurement. -/
def localRead {S : Finset ι} (L : CL.RegLinear F S)
    (ab : (Fin (Fintype.card S) → F) × (Fin (Fintype.card S) → F)) :
    Matrix (Fin (Fintype.card S) → F) (Fin (Fintype.card S) → F) ℂ :=
  synOf wZ (coordinateLinear L) ab.1 * synOf wX (CL.lperp (coordinateLinear L)) ab.2

theorem localRead_isPVM {S : Finset ι} (L : CL.RegLinear F S) : IsPVM (localRead L) := by
  apply sampling_hiding_isPVM
  simp only [CL.ker_lperp, CL.perp_perp]
  exact le_rfl

def joinRead (S : Finset ι)
    (a : ((Fin (Fintype.card S) → F) × (Fin (Fintype.card S) → F)) × ReadLabel F ι) :
    ReadLabel F ι :=
  (coordinateInsert S a.1.1 + a.2.1, coordinateInsert S a.1.2 + a.2.2)

def joinHide (S : Finset ι)
    (a : ((Fin (Fintype.card S) → F) × (Fin (Fintype.card S) → F)) × HideLabel F ι) :
    HideLabel F ι :=
  (coordinateInsert S a.1.1 + a.2.1, coordinateInsert S a.1.2 + a.2.2.1, a.2.2.2)

/-- The register part of the honest Read measurement, including all adaptive stages. -/
def readRegister : {ℓ : ℕ} → (P : CL.CLFun F ι ℓ) → (V : Finset ι) →
    P.SupportedOn V → ReadLabel F ι → Matrix (V → F) (V → F) ℂ
  | _, .zero, _, _, a => if a = (0, 0) then 1 else 0
  | _, .cons S L next, V, h, a =>
      registerOp (coordinateSplit S V h.1)
        (∑ q ∈ Finset.univ.filter (fun q => joinRead S q = a),
          adaptiveTensor (localRead L)
            (fun z => readRegister (next (coordinateInsert S z.1)) (V \ S)
              (h.2 (coordinateInsert S z.1))) q)

/-- Every adaptive Read family is a PVM, even for zero-probability branch labels. -/
theorem readRegister_isPVM {ℓ : ℕ} (P : CL.CLFun F ι ℓ)
    (V : Finset ι) (h : P.SupportedOn V) : IsPVM (readRegister P V h) := by
  induction P generalizing V with
  | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro a; simp only [readRegister]; split <;> simp
      · intro a; simp only [readRegister]; split <;> simp
      · simp [readRegister]
  | cons S L next ih =>
      exact registerOp_isPVM (coordinateSplit S V h.1)
        ((adaptiveTensor_isPVM (localRead L) _ (localRead_isPVM L)
          (fun z => ih _ _ (h.2 _))).coarse (joinRead S))

/-- At a stopping node, retain the full X tail and the first dual value, without reading Z. -/
def stopHideAnswer {ℓ : ℕ} (P : CL.CLFun F ι ℓ) (V : Finset ι) (x : V → F) :
    HideLabel F ι := firstHideAnswer P (insertRegister V x)

def stopHide {ℓ : ℕ} (P : CL.CLFun F ι ℓ) (V : Finset ι) :
    HideLabel F ι → Matrix (V → F) (V → F) ℂ := synOf wX (stopHideAnswer P V)

theorem stopHide_isPVM {ℓ : ℕ} (P : CL.CLFun F ι ℓ) (V : Finset ι) :
    IsPVM (stopHide P V) := by
  have hX : IsPVM (proj (wX (F := F) (n := V))) :=
    ⟨proj_conjTranspose isWeylFamily_wX,
      fun x => by rw [proj_mul_proj isWeylFamily_wX, if_pos rfl], sum_proj isWeylFamily_wX⟩
  exact hX.coarse (stopHideAnswer P V)

/-- The honest Hide measurement at zero-based stage `k`. Earlier stages read joint
Z/linear and X/dual-linear outcomes; the current stage and remaining tail use X only. -/
def hideRegister : {ℓ : ℕ} → (P : CL.CLFun F ι ℓ) → (k : ℕ) → (V : Finset ι) →
    P.SupportedOn V → HideLabel F ι → Matrix (V → F) (V → F) ℂ
  | _, P, 0, V, _, a => stopHide P V a
  | _, .zero, _ + 1, V, _, a => stopHide .zero V a
  | _, .cons S L next, k + 1, V, h, a =>
      registerOp (coordinateSplit S V h.1)
        (∑ q ∈ Finset.univ.filter (fun q => joinHide S q = a),
          adaptiveTensor (localRead L)
            (fun z => hideRegister (next (coordinateInsert S z.1)) k (V \ S)
              (h.2 (coordinateInsert S z.1))) q)

@[simp] theorem hideRegister_zero {ℓ : ℕ} (P : CL.CLFun F ι ℓ)
    (V : Finset ι) (h : P.SupportedOn V) (a : HideLabel F ι) :
    hideRegister P 0 V h a = stopHide P V a := by
  cases P <;> rfl

theorem hideRegister_zero_fun {ℓ : ℕ} (P : CL.CLFun F ι ℓ)
    (V : Finset ι) (h : P.SupportedOn V) : hideRegister P 0 V h = stopHide P V := by
  funext a
  exact hideRegister_zero P V h a

/-- Projectivity of every honest hiding level, including the branch-dependent later levels. -/
theorem hideRegister_isPVM {ℓ : ℕ} (P : CL.CLFun F ι ℓ) (k : ℕ)
    (V : Finset ι) (h : P.SupportedOn V) : IsPVM (hideRegister P k V h) := by
  induction P generalizing V k with
  | zero => cases k <;> exact stopHide_isPVM _ _
  | cons S L next ih =>
      cases k with
      | zero => exact stopHide_isPVM _ _
      | succ k =>
          exact registerOp_isPVM (coordinateSplit S V h.1)
            ((adaptiveTensor_isPVM (localRead L) _ (localRead_isPVM L)
              (fun z => ih _ _ _ (h.2 _))).coarse (joinHide S))

end MIPRE.Introspection.Honest

end
end

/- MIPRE.Foundations.Introspection.HonestRead -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Correctness of the adaptive honest Read measurement

The adaptive register measurement refines the actual CL question readout.
Consequently attaching the original question-dependent answer measurement gives
the honest Read PVM and perfect commutation and acceptance on Introspect/Read.
-/

noncomputable section

namespace MIPRE.Introspection.Honest

open Finset Matrix Classical Weyl
open scoped Kronecker
set_option linter.unusedSectionVars false

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι]

theorem restrict_insertRegister (S V : Finset ι) (h : S ⊆ V) (x : V → F) :
    coordinateRestrict S (insertRegister V x) = (coordinateSplit S V h x).1 := by
  funext i
  simp [coordinateRestrict, insertRegister, coordinateSplit,
    h ((Fintype.equivFin S).symm i).property]

theorem linear_insertRegister {S V : Finset ι} (h : S ⊆ V)
    (L : CL.RegLinear F S) (x : V → F) :
    L (insertRegister V x) =
      coordinateInsert S (coordinateLinear L (coordinateSplit S V h x).1) := by
  rw [← restrict_insertRegister S V h, coordinateLinear_restrict,
    coordinateInsert_restrict, CL.RegLinear.proj_apply]

theorem tail_insertRegister (S V : Finset ι) (h : S ⊆ V) (x : V → F) :
    CL.proj Sᶜ (insertRegister V x) =
      insertRegister (V \ S) (coordinateSplit S V h x).2 := by
  funext i
  by_cases hiS : i ∈ S <;> by_cases hiV : i ∈ V <;>
    simp [CL.proj_apply, insertRegister, coordinateSplit, hiS, hiV]

theorem localRead_entry_nonzero {S : Finset ι} (L : CL.RegLinear F S)
    (a : (Fin (Fintype.card S) → F) × (Fin (Fintype.card S) → F))
    (x x' : Fin (Fintype.card S) → F) (h : localRead L a x x' ≠ 0) :
    coordinateLinear L x = a.1 := by
  by_contra hn
  apply h
  rw [localRead, ← readout_eq_synOf, readout, Matrix.diagonal_mul]
  simp [hn]

/-- A nonzero Read entry has the claimed CL question on its computational row. -/
theorem readRegister_entry_nonzero {ℓ : ℕ} (P : CL.CLFun F ι ℓ)
    (V : Finset ι) (h : P.SupportedOn V) (a : ReadLabel F ι) (x x' : V → F)
    (ha : readRegister P V h a x x' ≠ 0) : P.eval (insertRegister V x) = a.1 := by
  induction P generalizing V a with
  | zero =>
      have hz : a = (0, 0) := by
        by_contra hn
        exact ha (by simp [readRegister, hn])
      subst a
      rfl
  | cons S L next ih =>
      simp only [readRegister, registerOp_apply, Matrix.sum_apply] at ha
      obtain ⟨q, hq, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
      have hj := (Finset.mem_filter.mp hq).2
      change localRead L q.1 (coordinateSplit S V h.1 x).1
          (coordinateSplit S V h.1 x').1 *
        readRegister (next (coordinateInsert S q.1.1)) (V \ S) (h.2 _)
          q.2 (coordinateSplit S V h.1 x).2 (coordinateSplit S V h.1 x').2 ≠ 0 at hterm
      have hl := localRead_entry_nonzero L q.1 _ _ (mul_ne_zero_iff.mp hterm).1
      have hr := ih (coordinateInsert S q.1.1) (V \ S) (h.2 _) q.2
        (coordinateSplit S V h.1 x).2 (coordinateSplit S V h.1 x').2
        (mul_ne_zero_iff.mp hterm).2
      rw [CL.CLFun.eval_cons, linear_insertRegister h.1 L x, hl,
        tail_insertRegister S V h.1 x, hr]
      exact congrArg Prod.fst hj

/-- Multiplying by the CL question readout selects precisely the reported question. -/
theorem readout_mul_readRegister {ℓ : ℕ} (P : CL.CLFun F ι ℓ)
    (V : Finset ι) (h : P.SupportedOn V) (y : ι → F) (a : ReadLabel F ι) :
    readout (fun x => P.eval (insertRegister V x)) y * readRegister P V h a =
      if y = a.1 then readRegister P V h a else 0 := by
  ext x x'
  rw [readout, Matrix.diagonal_mul]
  by_cases he : readRegister P V h a x x' = 0
  · by_cases hy : y = a.1 <;> simp [he, hy]
  · rw [readRegister_entry_nonzero P V h a x x' he]
    by_cases hy : y = a.1 <;> simp [hy, eq_comm]

/-- The first marginal of the honest Read PVM is exactly the source CL readout. -/
theorem readRegister_marginal {ℓ : ℕ} (P : CL.CLFun F ι ℓ)
    (V : Finset ι) (h : P.SupportedOn V) (y : ι → F) :
    (∑ yp, readRegister P V h (y, yp)) =
      readout (fun x => P.eval (insertRegister V x)) y := by
  calc
    _ = ∑ a : ReadLabel F ι, if y = a.1 then readRegister P V h a else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp
    _ = readout (fun x => P.eval (insertRegister V x)) y *
        (∑ a, readRegister P V h a) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      exact (readout_mul_readRegister P V h y a).symm
    _ = _ := by rw [(readRegister_isPVM P V h).sum_eq_one, mul_one]

def univRestriction : (ι → F) ≃ (↥(Finset.univ : Finset ι) → F) where
  toFun x i := x i
  invFun x i := x ⟨i, Finset.mem_univ i⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem insertRegister_univ (x : ι → F) :
    insertRegister Finset.univ (univRestriction x) = x := by
  funext i
  simp [insertRegister, univRestriction]

/-- The full adaptive Read measurement on the ambient Pauli register. -/
def readOp {ℓ : ℕ} (P : CL.CLFun F ι ℓ) (h : P.SupportedOn Finset.univ)
    (a : ReadLabel F ι) : Matrix (ι → F) (ι → F) ℂ :=
  registerOp univRestriction (readRegister P Finset.univ h a)

theorem readOp_isPVM {ℓ : ℕ} (P : CL.CLFun F ι ℓ) (h : P.SupportedOn Finset.univ) :
    IsPVM (readOp P h) := registerOp_isPVM _ (readRegister_isPVM P _ h)

theorem readout_mul_readOp {ℓ : ℕ} (P : CL.CLFun F ι ℓ)
    (h : P.SupportedOn Finset.univ) (y : ι → F) (a : ReadLabel F ι) :
    readout P.eval y * readOp P h a = if y = a.1 then readOp P h a else 0 := by
  ext x x'
  rw [readout, Matrix.diagonal_mul]
  by_cases he : readOp P h a x x' = 0
  · by_cases hy : y = a.1 <;> simp [he, hy]
  · have hs := readRegister_entry_nonzero P Finset.univ h a
      (univRestriction x) (univRestriction x') he
    rw [insertRegister_univ] at hs
    rw [hs]
    by_cases hy : y = a.1 <;> simp [hy, eq_comm]

theorem readOp_marginal {ℓ : ℕ} (P : CL.CLFun F ι ℓ)
    (h : P.SupportedOn Finset.univ) (y : ι → F) :
    (∑ yp, readOp P h (y, yp)) = readout P.eval y := by
  unfold readOp
  rw [← registerOp_sum, readRegister_marginal]
  ext x x'
  simp [readout, registerOp_apply, Matrix.diagonal_apply]

end MIPRE.Introspection.Honest

end
end

/- MIPRE.Foundations.Introspection.HidingRigidity -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The conditional estimate for the actual adjacent hiding test

The earlier answer is processed using the question reported in the later
answer. This is a conditional measurement, not a single fixed coarse-graining.
The resulting estimate is derived from the parsed game and its actual uniform
ordered-edge law, including the malformed-answer outcomes.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`).
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Matrix Classical
open scoped Kronecker ComplexOrder MatrixOrder

set_option linter.unusedSectionVars false

section Conditional

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] (Ψ : BipartiteModel 𝒞 𝒜 ℬ)
variable {A B Y Z : Type*} [Fintype A] [Fintype B] [DecidableEq B]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- Squared error of the conditional coarse comparison, retaining Bob's
conditioning index and summing every coarse outcome. -/
def conditionalCoarseDistance (M : POVMIn A 𝒜) (N : POVMIn B ℬ)
    (f : Y → A → Z) (g : B → Y × Z) : ℝ :=
  ∑ p : Y × Z, Ψ.snorm
    (Ψ.πB ((N.map g).op p) -
      Ψ.πA ((M.map (f p.1)).op p.2) * Ψ.πB (∑ z, (N.map g).op (p.1, z))) ^ 2

/-- Data processing when Alice's outcome map depends on a retained part of
Bob's outcome. The dependency remains inside the Born sum. -/
theorem conditional_bornProb_map (M : POVMIn A 𝒜) (N : POVMIn B ℬ)
    (f : Y → A → Z) (g : B → Y × Z) :
    (∑ p : Y × Z, Ψ.bornProb ((M.map (f p.1)).op p.2) ((N.map g).op p)) =
    ∑ b, ∑ a, (if f (g b).1 a = (g b).2 then (1 : ℝ) else 0) *
      Ψ.bornProb (M.op a) (N.op b) := by
  calc
    _ = ∑ p : Y × Z, ∑ b ∈ univ.filter (fun b => g b = p),
        Ψ.bornProb ((M.map (f (g b).1)).op (g b).2) (N.op b) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [POVMIn.map_op g N p, Ψ.bornProb_sum_right]
      apply Finset.sum_congr rfl
      intro b hb
      rw [(Finset.mem_filter.mp hb).2]
    _ = ∑ b, Ψ.bornProb ((M.map (f (g b).1)).op (g b).2) (N.op b) :=
      Finset.sum_fiberwise _ _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      rw [POVMIn.map_op, Ψ.bornProb_sum_left, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      split_ifs <;> simp

/-- Conditional consistency for an actual pair of measurements and explicit
outcome maps. The acceptance premise is solely a scalar tested probability. -/
theorem conditional_coarse_consistency (hΨ : ‖Ψ.ψ‖ = 1)
    (M : POVMIn A 𝒜) (N : POVMIn B ℬ) (hN : IsPVMIn N.op)
    (f : Y → A → Z) (g : B → Y × Z) (test : A → B → Bool)
    {δ : ℝ}
    (hwin : 1 - δ ≤ ∑ a, ∑ b,
      (if test a b = true then (1 : ℝ) else 0) * Ψ.bornProb (M.op a) (N.op b))
    (hcheck : ∀ a b, test a b = true → f (g b).1 a = (g b).2) :
    conditionalCoarseDistance Ψ M N f g ≤ 2 * δ := by
  let P (p : Y × Z) := (N.map g).op p
  let R y := ∑ z, P (y, z)
  let C (p : Y × Z) : 𝒞 := Ψ.πA ((M.map (f p.1)).op p.2) * Ψ.πB (R p.1)
  have hP : IsPVMIn P := by
    rw [show P = _ from funext (POVMIn.map_op g N)]
    exact hN.coarse g
  have hR : IsPVMIn R := hP.marg_left
  have hCsa p : star (C p) = C p := by
    simp only [C, star_mul, ← map_star, POVMIn.star_op, hR.star_eq]
    exact (Ψ.commute _ _).eq.symm
  have hC0 p : 0 ≤ Ψ.π (C p) := by
    have hc : Commute (Ψ.π (Ψ.πA ((M.map (f p.1)).op p.2))) (Ψ.π (Ψ.πB (R p.1))) :=
      (Ψ.commute _ _).map Ψ.π
    simp only [C, map_mul]
    exact hc.mul_nonneg (Ψ.π_πA_nonneg (POVMIn.op_nonneg _ _)) (Ψ.π_πB_nonneg (hR.nonneg _))
  have hCsum : ∑ p, Ψ.π (C p) ≤ 1 := by
    apply le_of_eq
    rw [← map_sum]
    simp only [C, Fintype.sum_prod_type, ← Finset.sum_mul, ← map_sum, POVMIn.sum_op, map_one,
      one_mul]
    rw [hR.sum_eq_one, map_one, map_one]
  have hprod p : Ψ.πB (P p) * C p = Ψ.πA ((M.map (f p.1)).op p.2) * Ψ.πB (P p) := by
    obtain ⟨y, z⟩ := p
    dsimp only [C, R]
    rw [← mul_assoc, ← (Ψ.commute _ _).eq, mul_assoc, ← map_mul, joint_mul_marginal hP]
  have hdist := submeasurement_agreement_dist Ψ.toStateModel hΨ (fun p => Ψ.πB (P p)) C
    (hP.map Ψ.πB) hCsa hC0 hCsum
  have heq p : Ψ.qform (Ψ.πB (P p) * C p) =
      Ψ.bornProb ((M.map (f p.1)).op p.2) (P p) := by
    rw [hprod]
    rfl
  simp_rw [heq] at hdist
  have hagree : 1 - δ ≤ ∑ p : Y × Z,
      Ψ.bornProb ((M.map (f p.1)).op p.2) (P p) := by
    rw [show (∑ p : Y × Z, Ψ.bornProb ((M.map (f p.1)).op p.2) (P p)) =
      ∑ b, ∑ a, (if f (g b).1 a = (g b).2 then (1 : ℝ) else 0) *
        Ψ.bornProb (M.op a) (N.op b) from conditional_bornProb_map Ψ M N f g]
    refine hwin.trans ?_
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro b _
    apply Finset.sum_le_sum
    intro a _
    by_cases h : test a b = true
    · rw [if_pos h, if_pos (hcheck a b h)]
    · rw [if_neg h, zero_mul]
      exact mul_nonneg (by split_ifs <;> norm_num)
        (Ψ.bornProb_nonneg (M.op_nonneg a) (N.op_nonneg b))
  exact hdist.trans (by linarith)

end Conditional

namespace CLChecks

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

/-- Projecting an arbitrary claimed prefix recovers its first branch and the
remaining claimed prefix. No image-membership hypothesis is needed. -/
theorem proj_outputPrefix_cons {S T : Finset ι} {L : CL.RegLinear F S}
    {next : (ι → F) → CL.CLFun F ι ℓ}
    (hP : (CL.CLFun.cons S L next).SupportedOn T) (k : ℕ) (y : ι → F) :
    CL.proj S ((CL.CLFun.cons S L next).outputPrefix (k + 1) y) = CL.proj S y ∧
    CL.proj Sᶜ ((CL.CLFun.cons S L next).outputPrefix (k + 1) y) =
      (next (CL.proj S y)).outputPrefix k (CL.proj Sᶜ y) := by
  have hsub : prefixRegister (next (CL.proj S y)) k (CL.proj Sᶜ y) ⊆ Sᶜ := by
    intro i hi
    exact mem_compl.mpr (mem_sdiff.mp (prefixRegister_subset (hP.2 _) k _ hi)).2
  have hd : Disjoint S (prefixRegister (next (CL.proj S y)) k (CL.proj Sᶜ y)) :=
    disjoint_of_subset_right hsub disjoint_compl_right
  have hrest := proj_prefixRegister (hP.2 (CL.proj S y)) k (CL.proj Sᶜ y)
  rw [CL.CLFun.outputPrefix_cons]
  constructor
  · rw [map_add, CL.proj_proj_self, ← hrest, CL.proj_proj_of_disjoint hd, add_zero]
  · rw [map_add, CL.proj_proj_of_disjoint disjoint_compl_left, zero_add,
      ← hrest, CL.proj_proj_of_subset' hsub]

/-- The register of the next stage is already fixed by the reported prefix. -/
theorem prefixRegister_outputPrefix_succ {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (y : ι → F) :
    prefixRegister P (k + 1) (P.outputPrefix k y) = prefixRegister P (k + 1) y := by
  induction P generalizing T k y with
  | zero => simp [prefixRegister]
  | cons S L next ih =>
    cases k with
    | zero => simp [prefixRegister]
    | succ k =>
      obtain ⟨hfirst, hrest⟩ := proj_outputPrefix_cons hP k y
      simp only [prefixRegister]
      rw [hfirst, hrest, ih _ (hP.2 _) k _]

/-- The next dual readout depends only on the preceding reported prefix. -/
theorem dualReadout_outputPrefix {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (y x : ι → F) :
    dualReadout P k (P.outputPrefix k y) x = dualReadout P k y x := by
  induction P generalizing T k y with
  | zero => simp [dualReadout]
  | cons S L next ih =>
    cases k with
    | zero => rfl
    | succ k =>
      obtain ⟨hfirst, hrest⟩ := proj_outputPrefix_cons hP k y
      simp only [dualReadout]
      rw [hfirst, hrest, ih _ (hP.2 _) k _]

end CLChecks

namespace TypedEstimates

section Parsed

variable {PauliType PauliAnswer F ι κ A : Type*}
  [Fintype PauliType] [DecidableEq PauliType] [Fintype PauliAnswer]
  [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype A] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]

/-- Retain exactly the later hiding answer's preceding question prefix as
the conditioning index. Malformed answers retain a separate index. -/
def hidingNextCondition (P : CL.CLFun F ι ℓ) (k : ℕ) :
    ParsedAnswer (ι → F) A PauliAnswer → Option (ι → F)
  | .hide y _ _ => some (P.outputPrefix (k + 1) y)
  | _ => none

/-- Process the earlier answer using the later reported question. The output
retains the earlier prefix, the new dual readout, and the untouched tail. -/
def hidingNextEarlier (P : CL.CLFun F ι ℓ) (k : ℕ) (v : Option (ι → F)) :
    ParsedAnswer (ι → F) A PauliAnswer → Option ((ι → F) × (ι → F) × (ι → F))
  | .hide y _ x => v.map fun z =>
      (P.outputPrefix k y, CLChecks.dualReadout P (k + 1) z x,
        CL.proj (CLChecks.prefixRegister P (k + 2) z)ᶜ x)
  | _ => none

/-- The actual coarse later answer. Both the factor for the new dual output
and the tail projector use that answer's own reported question. -/
def hidingNextLater (P : CL.CLFun F ι ℓ) (k : ℕ)
    (a : ParsedAnswer (ι → F) A PauliAnswer) :
    Option (ι → F) × Option ((ι → F) × (ι → F) × (ι → F)) :=
  (hidingNextCondition P k a, match a with
    | .hide y yp x => some
        (P.outputPrefix k y,
          CL.proj (P.factorOfPrefix (k + 1) (P.outputPrefix (k + 1) y)) yp,
          CL.proj (CLChecks.prefixRegister P (k + 2) y)ᶜ x)
    | _ => none)

/-- The parsed adjacent-hiding check supplies the conditional accepted-answer
relation; no condition on honestly sampled or in-image answers is imposed. -/
theorem hiding_next_accepts_conditional
    (L : Bool → CL.CLFun F ι ℓ) (X Z : PauliType)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → PauliAnswer → PauliAnswer → Bool)
    (w : Bool) (k j : Fin ℓ) (hk : k.val + 1 = j.val)
    (hL : (L w).SupportedOn univ)
    {a b : ParsedAnswer (ι → F) A PauliAnswer}
    (h : TypedPredicate.check L X Z projectPauli D DP
      (QuestionType.hide w k) (QuestionType.hide w j) a b = true) :
    hidingNextEarlier (L w) k.val (hidingNextLater (L w) k.val b).1 a =
      (hidingNextLater (L w) k.val b).2 := by
  have hf := TypedPredicate.check_formats L X Z projectPauli D DP h
  cases a with
  | pauli a => simp [TypedPredicate.fits] at hf
  | pair y a => simp [TypedPredicate.fits] at hf
  | read y yp a => simp [TypedPredicate.fits] at hf
  | hide y yp x =>
    cases b with
    | pauli b => simp [TypedPredicate.fits] at hf
    | pair z b => simp [TypedPredicate.fits] at hf
    | read z zp b => simp [TypedPredicate.fits] at hf
    | hide z zp t =>
      have hc := TypedPredicate.check_hiding_next L X Z projectPauli D DP w k j hk h
      simp only [hidingNextEarlier, hidingNextLater, hidingNextCondition, Option.map_some,
        CLChecks.dualReadout_outputPrefix hL,
        show k.val + 2 = (k.val + 1) + 1 by omega,
        CLChecks.prefixRegister_outputPrefix_succ hL]
      exact congrArg some (Prod.ext hc.1 (Prod.ext hc.2.2.2.symm hc.2.2.1))

/-- **Actual adjacent-hiding conditional estimate.** The source induction's
first step follows from the parsed verifier with error `2 |E| ε`. Alice's
coarse measurement depends on Bob's retained question; Bob's marginal is the
sum over all tested coarse answers. This is not an unconditional marginal
distance and does not assume the later ideal hiding form. -/
theorem hiding_next_conditional_estimate
    (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
      PauliAnswer → PauliAnswer → Bool)
    (Ψ : BipartiteModel 𝒞 𝒜 ℬ) (hΨ : ‖Ψ.ψ‖ = 1)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) 𝒜)
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) ℬ)
    {ε : ℝ} (hfail : 1 - Ψ.povmValue (parsedGame E X Z P L projectPauli D DP) MA MB ≤ ε)
    (w : Bool) (k j : Fin ℓ) (hk : k.val + 1 = j.val)
    (hL : (L w).SupportedOn univ)
    (hMB : IsPVMIn (MB (QuestionType.hide w j, 0)).op) :
    conditionalCoarseDistance Ψ (MA (QuestionType.hide w k, 0)) (MB (QuestionType.hide w j, 0))
      (hidingNextEarlier (L w) k.val) (hidingNextLater (L w) k.val) ≤
        2 * (TypeGraph.edges E X Z ℓ).card * ε := by
  let G := parsedGame E X Z P L projectPauli D DP
  let q : CL.Detyping.Question (QuestionType PauliType ℓ) κ := (QuestionType.hide w k, 0)
  let r : CL.Detyping.Question (QuestionType PauliType ℓ) κ := (QuestionType.hide w j, 0)
  have hterm := Ψ.sum_mul_condFail_le (G := G) (MA := MA) (MB := MB) hΨ hfail {(q, r)}
  simp only [sum_singleton] at hterm
  change (TypedPresentation.game E X Z ℓ P (questionCheck L X Z projectPauli D DP)).μ
    (.inr (.hide k, w), 0) (.inr (.hide j, w), 0) * Ψ.condFail G MA MB q r ≤ ε at hterm
  rw [TypedPresentation.mu_aux E X Z P (questionCheck L X Z projectPauli D DP)
    (.hide k) (.hide j) w w (TypeGraph.adj_hide_next E X Z w k j hk), inv_mul_eq_div] at hterm
  have hc : (0 : ℝ) < (TypeGraph.edges E X Z ℓ).card := by
    exact_mod_cast (TypeGraph.edges_nonempty E X Z ℓ).card_pos
  have hcond := (div_le_iff₀ hc).mp hterm
  have hwin : 1 - (TypeGraph.edges E X Z ℓ).card * ε ≤ Ψ.condWin G MA MB q r := by
    unfold BipartiteModel.condFail at hcond
    nlinarith
  have h := conditional_coarse_consistency Ψ hΨ (MA q) (MB r) hMB (hidingNextEarlier (L w) k.val) (hidingNextLater (L w) k.val)
    (G.D q r)
    (δ := (TypeGraph.edges E X Z ℓ).card * ε)
    hwin
    (fun a b hab => hiding_next_accepts_conditional L X Z projectPauli D
      (fun p s => DP p s 0 0) w k j hk hL hab)
  dsimp only [q, r] at h
  exact h.trans_eq (mul_assoc (2 : ℝ) (TypeGraph.edges E X Z ℓ).card ε).symm

end Parsed

end TypedEstimates

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.ParserAnswers -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Executable introspection answer format and internal-cutoff checks

The register length `Q` and original-answer bound `R` are supplied constants.
Introspect and Sample use `pairCheck`; Read uses `tripleCheck Q R false`;
Hide uses `tripleCheck Q Q true`. Exact binary tuple re-encoding rejects all
malformed delimiters, extra fields, and trailing bits. The bound on the
original answer is checked here, independently of any outer tuple cutoff.
-/

noncomputable section

namespace MIPRE.Introspection.AnswerParser

open Cost Cost.PolyTimeFun CL.Detyping.Program
open CL.Detyping.DeciderProgram (lengthNat lengthNat_apply)

def pairBits (y a : BitStr) : BitStr := field y ++ field a

def tripleBits (y yp a : BitStr) : BitStr := field y ++ (field yp ++ field a)

@[simp] theorem pairBits_length (y a : BitStr) :
    (pairBits y a).length = 2 * (y.length + a.length + 2) := by
  simp [pairBits]; omega

@[simp] theorem tripleBits_length (y yp a : BitStr) :
    (tripleBits y yp a).length = 2 * (y.length + yp.length + a.length + 3) := by
  simp [tripleBits]; omega

theorem pairBits_injective {y a z b : BitStr} (h : pairBits y a = pairBits z b) :
    y = z ∧ a = b := by
  obtain ⟨hy, ha⟩ := field_append_injective y z (field a) (field b) h
  exact ⟨hy, (field_append_injective a b [] [] (by simpa using ha)).1⟩

theorem tripleBits_injective {y yp a z zp b : BitStr}
    (h : tripleBits y yp a = tripleBits z zp b) : y = z ∧ yp = zp ∧ a = b := by
  obtain ⟨hy, hr⟩ := field_append_injective y z (pairBits yp a) (pairBits zp b) h
  exact ⟨hy, pairBits_injective hr⟩

def pairParts (Q : ℕ) (bs : BitStr) : BitStr × BitStr :=
  (payload (bs.take (2 * Q + 2)), payload (bs.drop (2 * Q + 2)))

def tripleParts (Q : ℕ) (bs : BitStr) : BitStr × BitStr × BitStr :=
  (payload (bs.take (2 * Q + 2)), pairParts Q (bs.drop (2 * Q + 2)))

@[simp] theorem pairParts_pairBits (Q : ℕ) (y a : BitStr) (hy : y.length = Q) :
    pairParts Q (pairBits y a) = (y, a) := by
  have hlen : (field y).length = 2 * Q + 2 := by simp [hy]
  simp [pairParts, pairBits, ← hlen]

@[simp] theorem tripleParts_tripleBits (Q : ℕ) (y yp a : BitStr)
    (hy : y.length = Q) (hyp : yp.length = Q) :
    tripleParts Q (tripleBits y yp a) = (y, yp, a) := by
  have hlen : (field y).length = 2 * Q + 2 := by simp [hy]
  simp only [tripleParts, tripleBits, ← hlen, List.take_left, payload_field,
    List.drop_left, Prod.mk.injEq, true_and]
  exact pairParts_pairBits Q yp a hyp

def pairPartsProg (Q : ℕ) : PolyTimeFun BitStr (BitStr × BitStr) :=
  (payloadProg.comp (ap₂ take (PolyTimeFun.id BitStr) (const (unary (2 * Q + 2))))).pair
    (payloadProg.comp (ap₂ drop (PolyTimeFun.id BitStr) (const (unary (2 * Q + 2)))))

@[simp] theorem pairPartsProg_apply (Q : ℕ) (bs : BitStr) :
    pairPartsProg Q bs = pairParts Q bs := by simp [pairPartsProg, pairParts]

def triplePartsProg (Q : ℕ) : PolyTimeFun BitStr (BitStr × BitStr × BitStr) :=
  (fst.comp (pairPartsProg Q)).pair
    ((pairPartsProg Q).comp (ap₂ drop (PolyTimeFun.id BitStr) (const (unary (2 * Q + 2)))))

@[simp] theorem triplePartsProg_apply (Q : ℕ) (bs : BitStr) :
    triplePartsProg Q bs = tripleParts Q bs := by
  simp [triplePartsProg, tripleParts, pairParts]

def pairBitsProg : PolyTimeFun (BitStr × BitStr) BitStr :=
  ap₂ append (fieldProg.comp fst) (fieldProg.comp snd)

@[simp] theorem pairBitsProg_apply (p : BitStr × BitStr) :
    pairBitsProg p = pairBits p.1 p.2 := rfl

def tripleBitsProg : PolyTimeFun (BitStr × BitStr × BitStr) BitStr :=
  ap₂ append (fieldProg.comp fst) (pairBitsProg.comp snd)

@[simp] theorem tripleBitsProg_apply (p : BitStr × BitStr × BitStr) :
    tripleBitsProg p = tripleBits p.1 p.2.1 p.2.2 := rfl

def pairValid (Q R : ℕ) (bs : BitStr) : Prop :=
  let p := pairParts Q bs
  bs = pairBits p.1 p.2 ∧ p.1.length = Q ∧ p.2.length ≤ R

def tripleValid (Q R : ℕ) (exactLast : Bool) (bs : BitStr) : Prop :=
  let p := tripleParts Q bs
  bs = tripleBits p.1 p.2.1 p.2.2 ∧ p.1.length = Q ∧ p.2.1.length = Q ∧
    (if exactLast then p.2.2.length = R else p.2.2.length ≤ R)

instance (Q R : ℕ) (bs : BitStr) : Decidable (pairValid Q R bs) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance (Q R : ℕ) (exactLast : Bool) (bs : BitStr) : Decidable (tripleValid Q R exactLast bs) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem decide_and_if (p q : Prop) [Decidable p] [Decidable q] :
    (if p then decide q else false) = decide (p ∧ q) := by
  by_cases h : p <;> simp [h]

/-- Concrete format and internal original-answer-cutoff check for Introspect/Sample. -/
def pairCheck (Q R : ℕ) : PolyTimeFun BitStr Bool :=
  let p := pairPartsProg Q
  ite (ap₂ treeEq encoded (encoded.comp (pairBitsProg.comp p)))
    (ite (ap₂ SAT.ArrayProg.eqNat (lengthNat.comp (fst.comp p)) (const Q))
      (ap₂ leNat (lengthNat.comp (snd.comp p)) (const R)) (const false)) (const false)

theorem pairCheck_apply (Q R : ℕ) (bs : BitStr) :
    pairCheck Q R bs = decide (pairValid Q R bs) := by
  simp only [pairCheck, pairValid, PolyTimeFun.ite_apply, ap₂_apply, comp_apply,
    encoded_apply, treeEq_apply, pairBitsProg_apply, pairPartsProg_apply, fst_apply,
    snd_apply, lengthNat_apply, SAT.ArrayProg.eqNat_apply, leNat_apply, const_apply,
    encode_injective.eq_iff, decide_eq_true_eq]
  rw [decide_and_if, decide_and_if]
  rfl

/-- Concrete format check for Read (`exactLast=false`) or Hide (`exactLast=true`). -/
def tripleCheck (Q R : ℕ) (exactLast : Bool) : PolyTimeFun BitStr Bool :=
  let p := triplePartsProg Q
  let finalLength := lengthNat.comp (snd.comp (snd.comp p))
  let lastCheck := if exactLast then ap₂ SAT.ArrayProg.eqNat finalLength (const R)
    else ap₂ leNat finalLength (const R)
  ite (ap₂ treeEq encoded (encoded.comp (tripleBitsProg.comp p)))
    (ite (ap₂ SAT.ArrayProg.eqNat (lengthNat.comp (fst.comp p)) (const Q))
      (ite (ap₂ SAT.ArrayProg.eqNat (lengthNat.comp (fst.comp (snd.comp p))) (const Q))
        lastCheck (const false)) (const false)) (const false)

theorem tripleCheck_apply (Q R : ℕ) (exactLast : Bool) (bs : BitStr) :
    tripleCheck Q R exactLast bs = decide (tripleValid Q R exactLast bs) := by
  cases exactLast <;>
    simp only [tripleCheck, tripleValid, Bool.false_eq_true,
      if_false, if_true, PolyTimeFun.ite_apply, ap₂_apply, comp_apply,
      encoded_apply, treeEq_apply, tripleBitsProg_apply, triplePartsProg_apply, fst_apply,
      snd_apply, lengthNat_apply, SAT.ArrayProg.eqNat_apply, leNat_apply, const_apply,
      encode_injective.eq_iff, decide_eq_true_eq] <;>
    rw [decide_and_if, decide_and_if, decide_and_if]

theorem pairCheck_iff (Q R : ℕ) (bs : BitStr) : pairCheck Q R bs = true ↔
    ∃ y a, y.length = Q ∧ a.length ≤ R ∧ bs = pairBits y a := by
  rw [pairCheck_apply, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hy, ha⟩
    exact ⟨_, _, hy, ha, h⟩
  · rintro ⟨y, a, hy, ha, rfl⟩
    simp [pairValid, pairParts_pairBits Q y a hy, hy, ha]

theorem tripleCheck_iff (Q R : ℕ) (exactLast : Bool) (bs : BitStr) :
    tripleCheck Q R exactLast bs = true ↔
      ∃ y yp a, y.length = Q ∧ yp.length = Q ∧
        (if exactLast then a.length = R else a.length ≤ R) ∧ bs = tripleBits y yp a := by
  rw [tripleCheck_apply, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hy, hyp, ha⟩
    exact ⟨_, _, _, hy, hyp, ha, h⟩
  · rintro ⟨y, yp, a, hy, hyp, ha, rfl⟩
    simp [tripleValid, tripleParts_tripleBits Q y yp a hy hyp, hy, hyp, ha]

/-- In particular, an encoded pair with a wrong register length or long `a` is rejected. -/
theorem pairCheck_pairBits (Q R : ℕ) (y a : BitStr) :
    pairCheck Q R (pairBits y a) = true ↔ y.length = Q ∧ a.length ≤ R := by
  rw [pairCheck_iff]
  constructor
  · rintro ⟨z, b, hz, hb, he⟩
    obtain ⟨rfl, rfl⟩ := pairBits_injective he
    exact ⟨hz, hb⟩
  · rintro ⟨hy, ha⟩
    exact ⟨y, a, hy, ha, rfl⟩

theorem tripleCheck_tripleBits (Q R : ℕ) (exactLast : Bool) (y yp a : BitStr) :
    tripleCheck Q R exactLast (tripleBits y yp a) = true ↔
      y.length = Q ∧ yp.length = Q ∧
        (if exactLast then a.length = R else a.length ≤ R) := by
  rw [tripleCheck_iff]
  constructor
  · rintro ⟨z, zp, b, hz, hzp, hb, he⟩
    obtain ⟨rfl, rfl, rfl⟩ := tripleBits_injective he
    exact ⟨hz, hzp, hb⟩
  · rintro ⟨hy, hyp, ha⟩
    exact ⟨y, yp, a, hy, hyp, ha, rfl⟩

/-- The repaired strict `8Q` outer cutoff contains every honest pair tuple. -/
theorem pairBits_lt_outer (Q R : ℕ) (hQ : 4 ≤ Q) (hR : 3 * R ≤ Q)
    (y a : BitStr) (hy : y.length = Q) (ha : a.length ≤ R) :
    (pairBits y a).length < 8 * Q := by rw [pairBits_length, hy]; omega

/-- The repaired strict `8Q` outer cutoff contains every honest Read tuple. -/
theorem readBits_lt_outer (Q R : ℕ) (hQ : 4 ≤ Q) (hR : 3 * R ≤ Q)
    (y yp a : BitStr) (hy : y.length = Q) (hyp : yp.length = Q) (ha : a.length ≤ R) :
    (tripleBits y yp a).length < 8 * Q := by rw [tripleBits_length, hy, hyp]; omega

/-- The repaired strict `8Q` outer cutoff contains every honest Hide tuple. -/
theorem hideBits_lt_outer (Q : ℕ) (hQ : 4 ≤ Q)
    (y yp x : BitStr) (hy : y.length = Q) (hyp : yp.length = Q) (hx : x.length = Q) :
    (tripleBits y yp x).length < 8 * Q := by rw [tripleBits_length, hy, hyp, hx]; omega

theorem pairCheck_original_cutoff (Q R : ℕ) (bs : BitStr)
    (h : pairCheck Q R bs = true) : (pairParts Q bs).2.length ≤ R := by
  rw [pairCheck_apply, decide_eq_true_eq] at h
  exact h.2.2

theorem readCheck_original_cutoff (Q R : ℕ) (bs : BitStr)
    (h : tripleCheck Q R false bs = true) : (tripleParts Q bs).2.2.length ≤ R := by
  rw [tripleCheck_apply, decide_eq_true_eq] at h
  exact h.2.2.2

end MIPRE.Introspection.AnswerParser

end

end


