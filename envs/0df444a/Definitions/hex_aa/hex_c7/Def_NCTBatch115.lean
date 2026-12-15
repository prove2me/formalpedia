-- Prove2me | Definitions.hex_aa.hex_c7.Def_NCTBatch115
-- name    : NCTBatch115
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:28:50.084309+00:00
-- url     : https://prove2.me/theorems/aac7c8af-fff4-5c77-b403-ac412aca7835
-- title:
--   Stability under measurement completion
-- statement:
--   A family of submeasurements can be completed to measurements. The stability inequalities bound the change of value due to the additional outcomes and permit this operation inside the question reduction.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Introspection/Readout.lean
--   Companion modules in the same revision include MIPRE.Foundations.Introspection.ValueStability, MIPRE.Foundations.Introspection.SubmeasurementCompletion, MIPRE.Foundations.Introspection.Runtime, MIPRE.Foundations.Introspection.TypedPresentation, MIPRE.Foundations.Introspection.AuxiliaryCanonicalProgram.

import Definitions.hex_00.hex_7f.Def_NCTBatch099
import Definitions.hex_c8.hex_33.Def_NCTBatch072
import Definitions.hex_3e.hex_2b.Def_NCTCompose01
import Definitions.hex_22.hex_b3.Def_NCTSof18
import Definitions.hex_3d.hex_6e.Def_NCTSof09
import Definitions.hex_c3.hex_75.Def_NCTBatch051
import Definitions.hex_05.hex_85.Def_NCTBatch106
import Definitions.hex_9f.hex_d9.Def_NCTBatch107
import Definitions.hex_06.hex_b2.Def_NCTBatch038
import Definitions.hex_df.hex_11.Def_NCTBatch085
import Definitions.hex_fc.hex_da.Def_NCTBatch121
import Definitions.hex_10.hex_86.Def_NCTBatch093
import Definitions.hex_f3.hex_79.Def_NCTBatch054
import Definitions.hex_69.hex_43.Def_NCTBatch096
import Definitions.hex_37.hex_6d.Def_NCTBatch090
import Definitions.hex_f4.hex_19.Def_NCTSof02

/- MIPRE.Foundations.Introspection.ValueStability -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Value stability for the introspection induction

The induction replaces projective measurements using summed squared state
distance. The resulting change in test acceptance is dimension independent:
`2 sqrt(delta)` per party. Summing outcomes before Cauchy--Schwarz avoids any
loss depending on the size of the introspection answer alphabet.

Everything is stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the
single-state facts for a state model `Ψ`, the facts about tests for a bipartite model `Ψ`, the
model playing the part of the state vector of the matrix analysis.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset

set_option linter.unusedSectionVars false

section State

variable {𝒞 : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] (Ψ : StateModel 𝒞)
  {C : Type*} [Fintype C]

/-- A subset of the outcomes of a projective measurement has squared mass at most one. -/
theorem pvm_subset_mass (hv : ‖Ψ.ψ‖ = 1) {M : C → 𝒞} (hM : IsPVMIn M) (s : Finset C) :
    ∑ c ∈ s, Ψ.snorm (M c) ^ 2 ≤ 1 := by
  have hall : ∑ c, Ψ.snorm (M c) ^ 2 = 1 := by
    simp_rw [Ψ.snorm_sq_eq_qform, hM.star_eq, hM.idem]
    rw [← Ψ.qform_sum, hM.sum_eq_one, Ψ.qform_one hv]
  rw [← hall]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

/-- Cauchy--Schwarz for a selected set of outcome-indexed operator products. -/
theorem abs_sum_qform_mul_le (s : Finset C) (M R : C → 𝒞) (hM : ∀ c, star (M c) = M c) :
    |∑ c ∈ s, Ψ.qform (M c * R c)| ≤
      Real.sqrt (∑ c ∈ s, Ψ.snorm (M c) ^ 2) *
        Real.sqrt (∑ c ∈ s, Ψ.snorm (R c) ^ 2) := by
  have hsq := sum_mul_sq_le_sq_mul_sq s (fun c => Ψ.snorm (M c)) (fun c => Ψ.snorm (R c))
  have hn : 0 ≤ ∑ c ∈ s, Ψ.snorm (M c) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hcs : (∑ c ∈ s, Ψ.snorm (M c) * Ψ.snorm (R c)) ≤
      Real.sqrt (∑ c ∈ s, Ψ.snorm (M c) ^ 2) *
        Real.sqrt (∑ c ∈ s, Ψ.snorm (R c) ^ 2) := by
    calc
      _ ≤ |∑ c ∈ s, Ψ.snorm (M c) * Ψ.snorm (R c)| := le_abs_self _
      _ = Real.sqrt ((∑ c ∈ s, Ψ.snorm (M c) * Ψ.snorm (R c)) ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((∑ c ∈ s, Ψ.snorm (M c) ^ 2) * ∑ c ∈ s, Ψ.snorm (R c) ^ 2) :=
        Real.sqrt_le_sqrt hsq
      _ = _ := Real.sqrt_mul hn _
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun c _ => ?_).trans hcs)
  simpa only [hM c] using Ψ.abs_qform_star_mul_le (M c) (R c)

/-- Changing a projective measurement by squared distance `delta` changes the
probability of any event by at most `2 sqrt(delta)`, with no outcome-count factor. -/
theorem pvm_event_stability (hv : ‖Ψ.ψ‖ = 1) {M R : C → 𝒞} (hM : IsPVMIn M) (hR : IsPVMIn R)
    (s : Finset C) {δ : ℝ} (hd : ∑ c, Ψ.snorm (M c - R c) ^ 2 ≤ δ) :
    |(∑ c ∈ s, Ψ.qform (M c)) - ∑ c ∈ s, Ψ.qform (R c)| ≤ 2 * Real.sqrt δ := by
  have hδ : 0 ≤ δ := (sum_nonneg fun _ _ => sq_nonneg _).trans hd
  have hds : ∑ c ∈ s, Ψ.snorm (M c - R c) ^ 2 ≤ δ :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans hd
  have h1 : |∑ c ∈ s, Ψ.qform (M c * (M c - R c))| ≤ Real.sqrt δ := by
    refine (abs_sum_qform_mul_le Ψ s M (fun c => M c - R c) hM.star_eq).trans ?_
    calc
      _ ≤ Real.sqrt 1 * Real.sqrt δ := mul_le_mul
        (Real.sqrt_le_sqrt (pvm_subset_mass Ψ hv hM s)) (Real.sqrt_le_sqrt hds)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by rw [Real.sqrt_one, one_mul]
  have h2 : |∑ c ∈ s, Ψ.qform ((M c - R c) * R c)| ≤ Real.sqrt δ := by
    refine (abs_sum_qform_mul_le Ψ s (fun c => M c - R c) R
      (fun c => by rw [star_sub, hM.star_eq, hR.star_eq])).trans ?_
    calc
      _ ≤ Real.sqrt δ * Real.sqrt 1 := mul_le_mul (Real.sqrt_le_sqrt hds)
        (Real.sqrt_le_sqrt (pvm_subset_mass Ψ hv hR s))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by rw [Real.sqrt_one, mul_one]
  have heq : (∑ c ∈ s, Ψ.qform (M c)) - ∑ c ∈ s, Ψ.qform (R c) =
      (∑ c ∈ s, Ψ.qform (M c * (M c - R c))) +
        ∑ c ∈ s, Ψ.qform ((M c - R c) * R c) := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro c _
    rw [← Ψ.qform_sub, ← Ψ.qform_add]
    congr 1
    rw [mul_sub, sub_mul, hM.idem, hR.idem]
    abel
  rw [heq]
  exact (abs_add_le _ _).trans (by linarith)

end State

section Bipartite

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] (Ψ : BipartiteModel 𝒞 𝒜 ℬ)
  {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- Independent local projective measurements give a projective measurement of both answers. -/
theorem joint_isPVM (M : A → 𝒜) (Q : B → ℬ) (hM : IsPVMIn M) (hQ : IsPVMIn Q) :
    IsPVMIn (fun ab : A × B => Ψ.πA (M ab.1) * Ψ.πB (Q ab.2)) where
  star_eq ab := by rw [Ψ.star_πA_mul_πB, hM.star_eq, hQ.star_eq]
  idem ab := by rw [Ψ.πA_mul_πB_mul, hM.idem, hQ.idem]
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← map_sum, hQ.sum_eq_one, map_one, mul_one, ← map_sum,
      hM.sum_eq_one, map_one]
  orthogonal {ab ab'} h := by
    rw [Ψ.πA_mul_πB_mul]
    by_cases ha : ab.1 = ab'.1
    · have hb : ab.2 ≠ ab'.2 := fun hb => h (Prod.ext ha hb)
      rw [hQ.orthogonal hb, map_zero, mul_zero]
    · rw [hM.orthogonal ha, map_zero, zero_mul]

/-- Summing the unchanged party's projective outcomes removes that party from the error. -/
theorem joint_distance_left (M R : A → 𝒜) (Q : B → ℬ) (hQ : IsPVMIn Q) :
    (∑ ab : A × B, Ψ.snorm (Ψ.πA (M ab.1) * Ψ.πB (Q ab.2) - Ψ.πA (R ab.1) * Ψ.πB (Q ab.2)) ^ 2) =
      ∑ a, Ψ.stateSqNorm (M a - R a) := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  have heq (b : B) : Ψ.πA (M a) * Ψ.πB (Q b) - Ψ.πA (R a) * Ψ.πB (Q b) =
      Ψ.πA (M a - R a) * Ψ.πB (Q b) := by
    rw [map_sub, sub_mul]
  simp_rw [heq, Ψ.snorm_sq_eq_qform, Ψ.star_πA_mul_πB, Ψ.πA_mul_πB_mul, hQ.star_eq, hQ.idem]
  rw [← Ψ.qform_sum, ← Finset.mul_sum, ← map_sum, hQ.sum_eq_one, map_one, mul_one,
    Ψ.stateSqNorm_eq]

/-- The acceptance functional of one test on bare local measurement families. -/
def testAcceptance (D : A → B → Bool) (M : A → 𝒜) (Q : B → ℬ) : ℝ :=
  ∑ a, ∑ b, (if D a b then 1 else 0) * Ψ.bornProb (M a) (Q b)

/-- One player's projective replacement changes any test by at most `2 sqrt(delta)`. -/
theorem testAcceptance_stability_left (hΨ : ‖Ψ.ψ‖ = 1) (D : A → B → Bool) (M R : A → 𝒜)
    (Q : B → ℬ) (hM : IsPVMIn M) (hR : IsPVMIn R) (hQ : IsPVMIn Q)
    {δ : ℝ} (hd : ∑ a, Ψ.stateSqNorm (M a - R a) ≤ δ) :
    |testAcceptance Ψ D M Q - testAcceptance Ψ D R Q| ≤ 2 * Real.sqrt δ := by
  have h := pvm_event_stability Ψ.toStateModel hΨ (joint_isPVM Ψ M Q hM hQ)
    (joint_isPVM Ψ R Q hR hQ) (univ.filter fun ab : A × B => D ab.1 ab.2)
    (δ := δ) (by rw [joint_distance_left Ψ M R Q hQ]; exact hd)
  simpa only [sum_filter, Fintype.sum_prod_type, testAcceptance, BipartiteModel.bornProb,
    ite_mul, one_mul, zero_mul] using h

/-- Swapping the two parties preserves test acceptance with the predicate arguments swapped. -/
theorem testAcceptance_swap (D : A → B → Bool) (M : A → 𝒜) (Q : B → ℬ) :
    testAcceptance Ψ.swap (fun b a => D a b) Q M = testAcceptance Ψ D M Q := by
  simp only [testAcceptance, BipartiteModel.bornProb_swap]
  exact sum_comm

/-- The corresponding replacement estimate on Bob's side, with its actual state norm. -/
theorem testAcceptance_stability_right (hΨ : ‖Ψ.ψ‖ = 1) (D : A → B → Bool) (M : A → 𝒜)
    (Q R : B → ℬ) (hM : IsPVMIn M) (hQ : IsPVMIn Q) (hR : IsPVMIn R)
    {δ : ℝ} (hd : ∑ b, Ψ.swap.stateSqNorm (Q b - R b) ≤ δ) :
    |testAcceptance Ψ D M Q - testAcceptance Ψ D M R| ≤ 2 * Real.sqrt δ := by
  have h := testAcceptance_stability_left Ψ.swap hΨ (fun b a => D a b) Q R M hQ hR hM hd
  simpa only [testAcceptance_swap] using h

/-- Replacing both local PVMs costs the sum of their square-root errors. -/
theorem testAcceptance_stability (hΨ : ‖Ψ.ψ‖ = 1) (D : A → B → Bool) (M R : A → 𝒜)
    (Q T : B → ℬ) (hM : IsPVMIn M) (hR : IsPVMIn R) (hQ : IsPVMIn Q) (hT : IsPVMIn T)
    {δA δB : ℝ} (hA : ∑ a, Ψ.stateSqNorm (M a - R a) ≤ δA)
    (hB : ∑ b, Ψ.swap.stateSqNorm (Q b - T b) ≤ δB) :
    |testAcceptance Ψ D M Q - testAcceptance Ψ D R T| ≤
      2 * Real.sqrt δA + 2 * Real.sqrt δB := by
  have hleft := testAcceptance_stability_left Ψ hΨ D M R Q hM hR hQ hA
  have hright := testAcceptance_stability_right Ψ hΨ D R Q T hR hQ hT hB
  calc
    _ ≤ |testAcceptance Ψ D M Q - testAcceptance Ψ D R Q| +
        |testAcceptance Ψ D R Q - testAcceptance Ψ D R T| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add hleft hright

end Bipartite

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.SubmeasurementCompletion -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Completing a nearby submeasurement

The paper's `lem:replace-with-measurement`, with the explicit estimate
`2 δ + 4 sqrt δ` for the squared state norm. The outcome alphabet contributes no factor.

Stated for a state model (Phase 4 of `planning/mipco-track.md`), with the positivity of the
families on the represented operators, as in `StateModel.qform_sum_ge_of_close`: the joint
algebra of a model need not be ordered.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset

variable {𝒞 : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] (Ψ : StateModel 𝒞)
  {A : Type*} [Fintype A]

/-- Completing a positive submeasurement dominated by a POVM costs at most its missing mass. -/
theorem submeasurement_completion_mass (hΨ : ‖Ψ.ψ‖ = 1)
    (B C : A → 𝒞) (hB : ∀ a, 0 ≤ Ψ.π (B a)) (hC : ∀ a, 0 ≤ Ψ.π (C a))
    (hCsum : ∑ a, C a = 1) (hBC : ∀ a, Ψ.π (B a) ≤ Ψ.π (C a)) :
    (∑ a, Ψ.snorm (B a - C a) ^ 2) ≤ 1 - ∑ a, Ψ.qform (B a) := by
  classical
  have hdiff a : 0 ≤ Ψ.π (C a - B a) := by
    rw [map_sub]
    exact sub_nonneg.mpr (hBC a)
  have hdiff1 a : Ψ.π (C a - B a) ≤ 1 := by
    rw [map_sub]
    refine (sub_le_self _ (hB a)).trans ?_
    have h := Finset.single_le_sum (fun b (_ : b ∈ univ) => hC b) (mem_univ a)
    rwa [← map_sum, hCsum, map_one] at h
  have hterm a : Ψ.snorm (B a - C a) ^ 2 ≤ Ψ.qform (C a - B a) := by
    rw [Ψ.snorm_sub_comm]
    exact Ψ.snorm_sq_le_qform (hdiff a) (hdiff1 a)
  refine (Finset.sum_le_sum fun a _ => hterm a).trans_eq ?_
  simp_rw [Ψ.qform_sub]
  rw [Finset.sum_sub_distrib, ← Ψ.qform_sum, hCsum, Ψ.qform_one hΨ]

/-- A POVM completing a nearby submeasurement stays close to the original PVM. -/
theorem submeasurement_completion_dist (hΨ : ‖Ψ.ψ‖ = 1)
    (P B C : A → 𝒞) (hP : IsPVMIn P)
    (hB : ∀ a, 0 ≤ Ψ.π (B a)) (hC : ∀ a, 0 ≤ Ψ.π (C a))
    (hCsum : ∑ a, C a = 1) (hBC : ∀ a, Ψ.π (B a) ≤ Ψ.π (C a))
    {δ : ℝ} (hclose : ∑ a, Ψ.snorm (P a - B a) ^ 2 ≤ δ) :
    (∑ a, Ψ.snorm (P a - C a) ^ 2) ≤ 2 * δ + 4 * Real.sqrt δ := by
  have hBsum : ∑ a, Ψ.π (B a) ≤ 1 := by
    refine (Finset.sum_le_sum fun a _ => hBC a).trans_eq ?_
    rw [← map_sum, hCsum, map_one]
  have hmass := Ψ.qform_sum_ge_of_close hΨ hP hB hBsum hclose
  have hfill := submeasurement_completion_mass Ψ hΨ B C hB hC hCsum hBC
  have htri := Ψ.sum_snorm_sq_triangle univ P B C
  linarith

/-- Averaging preserves the completion estimate, by concavity of the square root. -/
theorem submeasurement_completion_dist_avg {X : Type*} [Fintype X]
    (D : X → ℝ) (hD0 : ∀ x, 0 ≤ D x) (hD1 : ∑ x, D x = 1) (hΨ : ‖Ψ.ψ‖ = 1)
    (P B C : X → A → 𝒞) (hP : ∀ x, IsPVMIn (P x))
    (hB : ∀ x a, 0 ≤ Ψ.π (B x a)) (hC : ∀ x a, 0 ≤ Ψ.π (C x a))
    (hCsum : ∀ x, ∑ a, C x a = 1) (hBC : ∀ x a, Ψ.π (B x a) ≤ Ψ.π (C x a))
    {δ : ℝ} (hclose : ∑ x, D x * ∑ a, Ψ.snorm (P x a - B x a) ^ 2 ≤ δ) :
    (∑ x, D x * ∑ a, Ψ.snorm (P x a - C x a) ^ 2) ≤
      2 * δ + 4 * Real.sqrt δ := by
  let E x := ∑ a, Ψ.snorm (P x a - B x a) ^ 2
  have hE0 x : 0 ≤ E x := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hpoint x := submeasurement_completion_dist Ψ hΨ (P x) (B x) (C x)
    (hP x) (hB x) (hC x) (hCsum x) (hBC x) (le_refl (E x))
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ univ) =>
    mul_le_mul_of_nonneg_left (hpoint x) (hD0 x))
  have hroot := (sum_weighted_sqrt_le D E hD0 hD1 hE0).trans (Real.sqrt_le_sqrt hclose)
  have heq : (∑ x, D x * (2 * E x + 4 * Real.sqrt (E x))) =
      2 * (∑ x, D x * E x) + 4 * ∑ x, D x * Real.sqrt (E x) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
  change _ ≤ ∑ x, D x * (2 * E x + 4 * Real.sqrt (E x)) at hsum
  rw [heq] at hsum
  linarith

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.Runtime -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Absolute simulation bounds on the original legal answer cut

Ambient boundedness controls input-size degree as well as a time coefficient.
On four bit strings of length at most `(2^n)^λ`, the resulting absolute cost has
a quadratic exponent in `λ`. The polynomial-exponent introspection budget
absorbs this cost without enlarging the original game's answer alphabet.

These lemmas concern actual source and universal-simulator runs. They do not
yet construct the introspective decider's format checks or other subtests.
-/

namespace MIPRE.Introspection

open Cost

/-- Exact linear size bound for the four fields of a legal decider query. -/
theorem legal_query_size_le (R : ℕ) (x y a b : BitStr)
    (hx : x.length ≤ R) (hy : y.length ≤ R)
    (ha : a.length ≤ R) (hb : b.length ≤ R) :
    esize (x, y, a, b) + 1 ≤ 16 * R + 8 := by
  have h1 := esize_bitStr_le x
  have h2 := esize_bitStr_le y
  have h3 := esize_bitStr_le a
  have h4 := esize_bitStr_le b
  simp only [esize_prod]
  omega

/-- Legal-input ambient costs fit the repaired budget with exponent five. -/
theorem legal_query_cost_le {lam n : ℕ} (hl : 1 ≤ lam) (hn : 1 ≤ n)
    (x y a b : BitStr)
    (hx : x.length ≤ (2 ^ n) ^ lam) (hy : y.length ≤ (2 ^ n) ^ lam)
    (ha : a.length ≤ (2 ^ n) ^ lam) (hb : b.length ≤ (2 ^ n) ^ lam) :
    (2 ^ n) ^ lam * (esize (x, y, a, b) + 1) ^ lam ≤ ansBound 5 lam n := by
  let u := lam * n
  have hlu : lam ≤ u := by dsimp [u]; nlinarith
  have hu : 1 ≤ u := hl.trans hlu
  have hR : (2 ^ n) ^ lam = 2 ^ u := by rw [← pow_mul]; congr 1; exact Nat.mul_comm _ _
  have hR1 : 1 ≤ 2 ^ u := Nat.one_le_pow _ _ (by decide)
  have hs : esize (x, y, a, b) + 1 ≤ 2 ^ (5 + u) := by
    calc esize (x, y, a, b) + 1 ≤ 16 * (2 ^ n) ^ lam + 8 :=
          legal_query_size_le _ x y a b hx hy ha hb
      _ ≤ 32 * 2 ^ u := by rw [hR]; omega
      _ = 2 ^ (5 + u) := by rw [pow_add]; norm_num
  have he : u + (5 + u) * lam ≤ (u + 1) ^ 5 := by
    have hc : 8 ≤ (u + 1) ^ 3 := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ (u + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    calc u + (5 + u) * lam ≤ u + (5 + u) * u := by gcongr
      _ ≤ 8 * (u + 1) ^ 2 := by nlinarith
      _ ≤ (u + 1) ^ 3 * (u + 1) ^ 2 := Nat.mul_le_mul_right _ hc
      _ = (u + 1) ^ 5 := by ring
  calc (2 ^ n) ^ lam * (esize (x, y, a, b) + 1) ^ lam
      ≤ 2 ^ u * (2 ^ (5 + u)) ^ lam := by rw [hR]; gcongr
    _ = 2 ^ (u + (5 + u) * lam) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ ((u + 1) ^ 5) := Nat.pow_le_pow_right (by decide) he

/-- An actual bounded decider halts within an absolute polynomial-exponent
budget on every input from the original answer cut. -/
theorem original_decider_haltsWithin {ℓ lam n : ℕ} (V : Verifier ℓ)
    (hV : V.IsBounded lam) (hn : 1 ≤ n) (x y a b : BitStr)
    (hx : x.length ≤ (2 ^ n) ^ lam) (hy : y.length ≤ (2 ^ n) ^ lam)
    (ha : a.length ≤ (2 ^ n) ^ lam) (hb : b.length ≤ (2 ^ n) ^ lam) :
    HaltsWithin V.decider.prog (encode (2 ^ n, x, y, a, b)) (ansBound 5 lam n) := by
  have htime := (hV.1 (2 ^ n) ((two_le_exp_index_iff n).mpr hn)).2.2
  obtain ⟨r, t, ht, hrun⟩ := htime (encode (x, y, a, b))
  exact ⟨r, t, ht.trans (legal_query_cost_le (by have := hV.two_le; omega) hn
    x y a b hx hy ha hb), hrun⟩

/-- Any fixed polynomial overhead is absorbed by another polynomial exponent. -/
theorem polynomial_ansBound (P : Polynomial ℕ) (k : ℕ) :
    ∃ C, ∀ lam n, 1 ≤ lam → 1 ≤ n →
      P.eval (ansBound k lam n) ≤ ansBound C lam n := by
  obtain ⟨d, hd⟩ := (PolyBounded.eval P PolyBounded.id).exists_le_pow
  refine ⟨k + d, fun lam n hl hn => ?_⟩
  have hz : 2 ≤ lam * n + 1 := by nlinarith
  have hb : 2 ≤ ansBound k lam n := by
    change 2 ^ 1 ≤ 2 ^ ((lam * n + 1) ^ k)
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.one_le_pow _ _ (by omega)
  have hc : d ≤ (lam * n + 1) ^ d :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hz d)
  calc P.eval (ansBound k lam n) ≤ (ansBound k lam n) ^ d := hd _ hb
    _ = 2 ^ ((lam * n + 1) ^ k * d) := by rw [ansBound, ← pow_mul]
    _ ≤ 2 ^ ((lam * n + 1) ^ k * (lam * n + 1) ^ d) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hc)
    _ = ansBound (k + d) lam n := by rw [← pow_add]

/-- Uniform absolute time for the actual universal simulation, on the original
legal question and answer cut. The exponent depends only on the universal machine. -/
theorem original_simulation_haltsWithin (U : UniversalMachine) :
    ∃ C, ∀ {ℓ lam n : ℕ} (V : Verifier ℓ), V.IsBounded lam → 1 ≤ n →
      ∀ x y a b : BitStr,
      x.length ≤ (2 ^ n) ^ lam → y.length ≤ (2 ^ n) ^ lam →
      a.length ≤ (2 ^ n) ^ lam → b.length ≤ (2 ^ n) ^ lam →
      HaltsWithin U.univ (.cons (encode V.decider.prog) (encode (2 ^ n, x, y, a, b)))
        (ansBound C lam n) := by
  obtain ⟨C, hC⟩ := polynomial_ansBound (U.bound.comp (Polynomial.C 64 * Polynomial.X)) 5
  refine ⟨C, fun {ℓ lam n} V hV hn x y a b hx hy ha hb => ?_⟩
  have hl : 1 ≤ lam := by have := hV.two_le; omega
  let R := (2 ^ n) ^ lam
  have hR1 : 1 ≤ R := Nat.one_le_pow _ _ (by positivity)
  have hnR : n ≤ R := by
    calc n ≤ 2 ^ n := Nat.lt_two_pow_self.le
      _ = (2 ^ n) ^ 1 := (pow_one _).symm
      _ ≤ R := Nat.pow_le_pow_right (by positivity) hl
  have hlR : lam ≤ R := by
    calc lam ≤ 2 ^ lam := Nat.lt_two_pow_self.le
      _ ≤ 2 ^ (n * lam) := Nat.pow_le_pow_right (by decide) (by nlinarith)
      _ = R := pow_mul _ _ _
  have hRB : R ≤ ansBound 5 lam n := by
    rw [show R = 2 ^ (lam * n) by dsimp [R]; rw [← pow_mul, Nat.mul_comm]]
    apply Nat.pow_le_pow_right (by decide)
    calc lam * n ≤ lam * n + 1 := by omega
      _ = (lam * n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (lam * n + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hcode : esize V.decider.prog ≤ lam :=
    (le_max_right V.sampler.size V.decider.size).trans hV.2
  have hdata : esize (2 ^ n, x, y, a, b) ≤ 33 * R := by
    have hs := legal_query_size_le R x y a b hx hy ha hb
    have hi := esize_nat_le (2 ^ n)
    rw [Nat.size_pow] at hi
    rw [esize_prod]
    omega
  obtain ⟨r, t, ht, hr⟩ := original_decider_haltsWithin V hV hn x y a b hx hy ha hb
  obtain ⟨t', ht', hr'⟩ := U.time_le _ _ _ _ hr
  refine ⟨r, t', ht'.trans ?_, hr'⟩
  calc U.bound.eval (esize V.decider.prog + (encode (2 ^ n, x, y, a, b)).size + t)
      ≤ U.bound.eval (64 * ansBound 5 lam n) := polynomial_eval_mono _ (by
          change esize V.decider.prog + esize (2 ^ n, x, y, a, b) + t ≤ _
          omega)
    _ ≤ ansBound C lam n := by
      simpa only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X] using hC lam n hl hn

end MIPRE.Introspection

end

/- MIPRE.Foundations.Introspection.TypedPresentation -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The typed introspection CL presentation

The three-level Pauli presentations are retained verbatim. Every auxiliary
type uses the zero presentation, padded to three levels with a full factor
partition. Both players use the same family. The corresponding finite game
has an exactly uniform ordered-edge law, and the cross-introspection edge
asks the two zero-content questions with probability the inverse edge count.
-/

noncomputable section

namespace MIPRE.Introspection.TypedPresentation

open Finset Classical

variable {PauliType F ι : Type*} [Fintype ι] [DecidableEq ι] [Semiring F] {ℓ : ℕ}

/-- The typed sampler's complete three-level CL family. -/
def family (P : PauliType → CL.CLFun F ι 3) : QuestionType PauliType ℓ → CL.CLFun F ι 3
  | .inl p => P p
  | .inr _ => CL.CLFun.zeroOn univ 3

/-- The auxiliary zero presentation still partitions the full register. -/
theorem family_exactlyOn (P : PauliType → CL.CLFun F ι 3)
    (hP : ∀ p, (P p).ExactlyOn univ) (t : QuestionType PauliType ℓ) :
    (family P t).ExactlyOn univ := by
  cases t with
  | inl p => exact hP p
  | inr t => exact CL.CLFun.zeroOn_exactlyOn univ 3 (by omega)

/-- All auxiliary questions have zero content. -/
@[simp] theorem eval_aux (P : PauliType → CL.CLFun F ι 3) (t : AuxType ℓ)
    (w : Bool) (z : ι → F) : (family P (.inr (t, w))).eval z = 0 :=
  CL.CLFun.eval_zeroOn univ 3 z

/-- The zero-content assertion holds at every truncation level. -/
theorem marginal_aux (P : PauliType → CL.CLFun F ι 3) (t : AuxType ℓ)
    (w : Bool) (j : ℕ) (z : ι → F) : ((family P (.inr (t, w))).truncate j).eval z = 0 :=
  CL.CLFun.eval_truncate_zeroOn univ 3 j z

/-- Every linear query for an auxiliary question is the zero map. -/
theorem linear_aux (P : PauliType → CL.CLFun F ι 3) (t : AuxType ℓ)
    (w : Bool) (j : ℕ) (u : ι → F) : (family P (.inr (t, w))).mapOfPrefix j u = 0 :=
  CL.CLFun.mapOfPrefix_zeroOn univ 3 j u

/-- The first auxiliary factor consumes the register; later factors are empty. -/
theorem factor_aux (P : PauliType → CL.CLFun F ι 3) (t : AuxType ℓ)
    (w : Bool) (j : ℕ) (u : ι → F) :
    (family P (.inr (t, w))).factorOfPrefix j u = if j = 0 then univ else ∅ := by
  simpa [family] using CL.CLFun.factorOfPrefix_zeroOn (F := F) (univ : Finset ι) 3 j u

/-- Auxiliary questions jointly have zero content even though their seed is shared. -/
theorem joint_aux_zero (P : PauliType → CL.CLFun F ι 3) (t u : AuxType ℓ)
    (w w' : Bool) (z : ι → F) :
    ((family P (.inr (t, w))).eval z, (family P (.inr (u, w'))).eval z) = (0, 0) := by simp

section Game

variable [Fintype PauliType] [DecidableEq PauliType]
  {A B : Type*} [Fintype A] [Fintype B]

/-- The actual finite typed introspection game, for the supplied decision predicate. -/
def game (E : PauliType → PauliType → Bool) (X Z : PauliType) (ℓ : ℕ)
    (P : PauliType → CL.CLFun (ZMod 2) ι 3)
    (D : CL.Detyping.Question (QuestionType PauliType ℓ) ι →
      CL.Detyping.Question (QuestionType PauliType ℓ) ι → A → B → Bool) :=
  CL.Detyping.typedGame (TypeGraph.Adj E X Z) (TypeGraph.edges_nonempty E X Z ℓ)
    (fun _ => family P) D

/-- A fixed edge between auxiliary types has exactly inverse-edge-count probability. -/
theorem mu_aux (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) ι 3)
    (D : CL.Detyping.Question (QuestionType PauliType ℓ) ι →
      CL.Detyping.Question (QuestionType PauliType ℓ) ι → A → B → Bool)
    (t u : AuxType ℓ) (w w' : Bool)
    (h : TypeGraph.Adj E X Z (.inr (t, w)) (.inr (u, w'))) :
    (game E X Z ℓ P D).μ (.inr (t, w), 0) (.inr (u, w'), 0) =
      ((TypeGraph.edges E X Z ℓ).card : ℝ)⁻¹ := by
  let G := TypeGraph.Adj (ℓ := ℓ) E X Z
  let e₀ : CL.Detyping.Edge G := ⟨(.inr (t, w), .inr (u, w')), by
    simp only [CL.Graph.edges, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h⟩
  have heq (e : CL.Detyping.Edge G) (z : ι → ZMod 2) :
      (CL.Detyping.typedQuestion (fun _ => family P) false (e, z),
        CL.Detyping.typedQuestion (fun _ => family P) true (e, z)) =
        ((.inr (t, w), 0), (.inr (u, w'), 0)) ↔ e = e₀ := by
    constructor
    · intro hh
      apply Subtype.ext
      have hh' := congrArg (fun p => (p.1.1, p.2.1)) hh
      exact hh'
    · rintro rfl
      simp [CL.Detyping.typedQuestion, e₀]
  unfold game CL.Detyping.typedGame SampledGame.game SampledGame.dist
  dsimp only
  simp only [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, heq,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
  have hc : (Fintype.card (ι → ZMod 2) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mul_inv_rev, mul_assoc, mul_left_comm, inv_mul_cancel₀ hc, mul_one]
  simp only [Fintype.card_coe, TypeGraph.edges]

/-- The cross-introspection test occurs at exactly the inverse ordered-edge count. -/
theorem mu_cross_introspect (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) ι 3)
    (D : CL.Detyping.Question (QuestionType PauliType ℓ) ι →
      CL.Detyping.Question (QuestionType PauliType ℓ) ι → A → B → Bool) :
    (game E X Z ℓ P D).μ (QuestionType.introspect false, 0) (QuestionType.introspect true, 0) =
      ((TypeGraph.edges E X Z ℓ).card : ℝ)⁻¹ :=
  mu_aux E X Z P D .introspect .introspect false true (TypeGraph.adj_cross_introspect E X Z)

/-- Failure on one auxiliary edge is bounded by the ordered-edge count times total failure. -/
theorem failAt_aux_le (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) ι 3)
    (D : CL.Detyping.Question (QuestionType PauliType ℓ) ι →
      CL.Detyping.Question (QuestionType PauliType ℓ) ι → A → B → Bool)
    (S : TensorProductStrategy (game E X Z ℓ P D))
    (t u : AuxType ℓ) (w w' : Bool)
    (h : TypeGraph.Adj E X Z (.inr (t, w)) (.inr (u, w'))) :
    S.failAt (.inr (t, w), 0) (.inr (u, w'), 0) ≤
      (TypeGraph.edges E X Z ℓ).card * (1 - S.value) := by
  let x : CL.Detyping.Question (QuestionType PauliType ℓ) ι := (.inr (t, w), 0)
  let y : CL.Detyping.Question (QuestionType PauliType ℓ) ι := (.inr (u, w'), 0)
  have hterm : (game E X Z ℓ P D).μ x y * S.failAt x y ≤ 1 - S.value := by
    rw [S.one_sub_value_eq_sum_failAt]
    apply le_trans (Finset.single_le_sum (f := fun q => (game E X Z ℓ P D).μ x q * S.failAt x q)
      (fun q _ => mul_nonneg ((game E X Z ℓ P D).μ_nonneg x q) (S.failAt_nonneg x q)) (mem_univ y))
    exact Finset.single_le_sum
      (fun p _ => Finset.sum_nonneg fun q _ =>
        mul_nonneg ((game E X Z ℓ P D).μ_nonneg p q) (S.failAt_nonneg p q)) (mem_univ x)
  change (game E X Z ℓ P D).μ (.inr (t, w), 0) (.inr (u, w'), 0) * _ ≤ _ at hterm
  rw [mu_aux E X Z P D t u w w' h, inv_mul_eq_div] at hterm
  have hc : (0 : ℝ) < (TypeGraph.edges E X Z ℓ).card := by
    exact_mod_cast (TypeGraph.edges_nonempty E X Z ℓ).card_pos
  simpa [mul_comm] using (div_le_iff₀ hc).mp hterm

/-- Near-perfect typed play gives the cross-introspection bound used in extraction. -/
theorem failAt_cross_introspect_le (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) ι 3)
    (D : CL.Detyping.Question (QuestionType PauliType ℓ) ι →
      CL.Detyping.Question (QuestionType PauliType ℓ) ι → A → B → Bool)
    (S : TensorProductStrategy (game E X Z ℓ P D)) {ε : ℝ} (hS : 1 - ε ≤ S.value) :
    S.failAt (QuestionType.introspect false, 0) (QuestionType.introspect true, 0) ≤
      (TypeGraph.edges E X Z ℓ).card * ε := by
  have h := failAt_aux_le E X Z P D S .introspect .introspect false true
    (TypeGraph.adj_cross_introspect E X Z)
  have hc : (0 : ℝ) ≤ (TypeGraph.edges E X Z ℓ).card := Nat.cast_nonneg _
  nlinarith

end Game
end MIPRE.Introspection.TypedPresentation

end
end

/- MIPRE.Foundations.Introspection.AuxiliaryCanonicalProgram -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Verified canonical binary elimination for auxiliary dual checks

The effective elimination library chooses the first nonzero coordinate at
each insertion. Its resulting pivot set is exactly the dimension-defined
canonical pivot set used by `CL.canonLin`. Thus its residual, not merely an
arbitrary equivalent quotient representative, computes that canonical map.
-/

noncomputable section
namespace MIPRE.Introspection.AuxiliaryCanonical
open Cost Cost.PolyTimeFun LowDegree.BinaryLinear
open Finset Submodule Module
variable {n t : ℕ}

theorem firstOne_before (bs : BitStr) (j : ℕ) (hj : j < firstOne bs) :
    bs.getD j false = false := by
  induction bs generalizing j with
  | nil => simp [firstOne] at hj
  | cons b bs ih =>
    cases b with
    | false =>
      cases j with
      | zero => rfl
      | succ j =>
        apply ih j
        simpa [firstOne,List.findIdx_cons] using hj
    | true => simp [firstOne,List.findIdx_cons] at hj

theorem firstOne_vector_before (v : Fin n → ZMod 2) (i : Fin n)
    (hi : i.val < firstOne (vectorBits v)) : v i = 0 := by
  have h := firstOne_before (vectorBits v) i hi
  rw [getD_vectorBits] at h
  rcases binary_eq_zero_or_one (v i) with hz | ho
  · exact hz
  · simp [bit,ho] at h

def Leading (b : List (Pivot n t)) : Prop :=
  ∀ p ∈ b, ∀ i : Fin n, i < p.1 → p.2.1 i = 0

theorem leading_insert {b : List (Pivot n t)} (hb : Leading b) (r : Row n t) :
    Leading (typedInsert b r) := by
  unfold typedInsert
  dsimp only
  split
  · intro p hp i hi
    rcases List.mem_append.mp hp with hp | hp
    · exact hb p hp i hi
    · obtain rfl := List.mem_singleton.mp hp
      exact firstOne_vector_before _ i hi
  · exact hb

theorem typedBasis_leading (rows : List (Row n t)) : Leading (typedBasis rows) := by
  suffices h : ∀ b, Leading b → Leading (rows.foldl typedInsert b) from h [] (by simp [Leading])
  induction rows with
  | nil => exact fun _ h => h
  | cons r rows ih => exact fun b hb => ih _ (leading_insert hb r)

theorem pivot_one {b : List (Pivot n t)} (hb : IsPivotBasis b) (p : Pivot n t)
    (hp : p ∈ b) : p.2.1 p.1 = 1 := by
  induction b with
  | nil => simp at hp
  | cons q b ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hb.1
    · exact ih hb.2.2 hp

theorem pivot_nodup {b : List (Pivot n t)} (hb : IsPivotBasis b) :
    (b.map Prod.fst).Nodup := by
  induction b with
  | nil => simp
  | cons p b ih =>
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hb.2.2⟩
    intro hm
    obtain ⟨q,hq,he⟩ := List.mem_map.mp hm
    have hz := hb.2.1 q hq
    have ho := pivot_one hb.2.2 q hq
    rw [he] at ho
    exact zero_ne_one (hz.symm.trans ho)

theorem pivotSpan_range (b : List (Pivot n t)) :
    pivotSpan b = Submodule.span (ZMod 2) (Set.range (pivotVectors b)) := by
  unfold pivotSpan
  congr 1
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hp
    exact ⟨⟨i,hi⟩,by simpa [pivotVectors] using congrArg (fun p : Pivot n t => p.2.1) he⟩
  · rintro ⟨i,rfl⟩
    exact ⟨b[i],List.getElem_mem i.isLt,rfl⟩

theorem finrank_pivotSpan {b : List (Pivot n t)} (hb : IsPivotBasis b) :
    finrank (ZMod 2) (pivotSpan b) = b.length := by
  rw [pivotSpan_range,finrank_span_eq_card hb.linearIndependent,Fintype.card_fin]

/-- A leading nonzero coordinate of a subspace vector is a canonical pivot. -/
theorem leading_mem_pivots (S : Submodule (ZMod 2) (Fin n → ZMod 2))
    (v : Fin n → ZMod 2) (hv : v ∈ S) (j : Fin n) (hj : v j ≠ 0)
    (hprev : ∀ i : Fin n, i < j → v i = 0) : j ∈ CL.pivots S := by
  have hm : v ∈ S ⊓ CL.tail (F := ZMod 2) n j.val :=
    ⟨hv,CL.mem_tail.mpr hprev⟩
  have hn : v ∉ S ⊓ CL.tail (F := ZMod 2) n (j.val+1) := by
    intro h
    exact hj (CL.mem_tail.mp h.2 j (Nat.lt_succ_self _))
  have hlt : S ⊓ CL.tail (F := ZMod 2) n (j.val+1) < S ⊓ CL.tail n j.val :=
    lt_of_le_of_ne (inf_le_inf_left _ (CL.tail_mono (Nat.le_succ _)))
      (fun he => hn (he ▸ hm))
  exact CL.mem_pivots.mpr (Submodule.finrank_lt_finrank_of_lt hlt)

/-- The program's stored pivot indices equal the source's canonical pivot set. -/
theorem pivot_set_canonical {b : List (Pivot n t)} (hb : IsPivotBasis b) (hl : Leading b) :
    (b.map Prod.fst).toFinset = CL.pivots (pivotSpan b) := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
    exact leading_mem_pivots (pivotSpan b) p.2.1 (Submodule.subset_span ⟨p,hp,rfl⟩)
      p.1 (by rw [pivot_one hb p hp]; exact one_ne_zero) (hl p hp)
  · rw [CL.card_pivots,finrank_pivotSpan hb,List.toFinset_card_of_nodup (pivot_nodup hb),
      List.length_map]

theorem reduce_sub_mem (S : Submodule (ZMod 2) (Fin n → ZMod 2))
    (b : List (Pivot n t)) (hb : ∀ p ∈ b, p.2.1 ∈ S) (r : Row n t) :
    r.1 - (typedReduce b r).1 ∈ S := by
  induction b generalizing r with
  | nil => change r.1-r.1 ∈ S; simp
  | cons p b ih =>
    have hp : r.1 - (typedReduceStep r p).1 ∈ S := by
      unfold typedReduceStep
      split
      · simpa using S.neg_mem (hb p (by simp))
      · simp
    have hr := ih (fun q hq => hb q (by simp [hq])) (typedReduceStep r p)
    change r.1 - (typedReduce b (typedReduceStep r p)).1 ∈ S
    simpa only [sub_add_sub_cancel] using S.add_mem hp hr

theorem typedReduce_canonLin {b : List (Pivot n t)} (hb : IsPivotBasis b) (hl : Leading b)
    (r : Row n t) : (typedReduce b r).1 = CL.canonLin (pivotSpan b) r.1 := by
  have hm : (typedReduce b r).1 ∈ CL.canonCompl (pivotSpan b) := by
    intro j hj
    rw [← pivot_set_canonical hb hl] at hj
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
    exact typedReduce_pivots_zero b hb r p hp
  have hs := reduce_sub_mem (pivotSpan b) b
    (fun p hp => Submodule.subset_span ⟨p,hp,rfl⟩) r
  have hz : CL.canonLin (pivotSpan b) (r.1-(typedReduce b r).1) = 0 := by
    exact (CL.ker_canonLin (pivotSpan b) ▸ hs : _ ∈ (CL.canonLin (pivotSpan b)).ker)
  rw [map_sub,show CL.canonLin (pivotSpan b) (typedReduce b r).1 = (typedReduce b r).1 from
    Submodule.projection_apply_of_mem_left (CL.isCompl_canonCompl (pivotSpan b)).symm hm] at hz
  exact (sub_eq_zero.mp hz).symm

/-- Canonical reduction for an arbitrary finite generating family. -/
theorem typedBasis_canonLin (rows : List (Row n t)) (v : Fin n → ZMod 2) :
    (typedReduce (typedBasis rows) (v,0)).1 = CL.canonLin (rowSpan rows) v := by
  rw [typedReduce_canonLin (typedBasis_isPivotBasis rows) (typedBasis_leading rows),typedBasis_span]

/-- A single uniform polynomial-time program for the exact canonical quotient
representative. The coefficient width is zero, since no certificate is output. -/
def canonicalProg : PolyTimeFun (List BitStr × BitStr) BitStr :=
  let rows := (map ((PolyTimeFun.id BitStr).pair (const ([] : BitStr)))).comp fst
  fst.comp (reduceRowsProg.comp ((basisRowsProg.comp rows).pair (snd.pair (const ([] : BitStr)))))

theorem canonicalProg_correct (vs : List (Fin n → ZMod 2)) (v : Fin n → ZMod 2) :
    canonicalProg (vs.map vectorBits,vectorBits v) =
      vectorBits (CL.canonLin (Submodule.span (ZMod 2) {x | x ∈ vs}) v) := by
  let rows : List (Row n 0) := vs.map (fun x => (x,0))
  have he : (vs.map vectorBits).map (fun x => (x,([] : BitStr))) = rows.map rowBits := by
    simp [rows,rowBits,vectorBits,List.map_map]
  change (reduceRows (basisRowsProg ((vs.map vectorBits).map (fun x => (x,([] : BitStr)))))
    (vectorBits v,[])).1 = _
  rw [he,basisRowsProg_correct]
  change (reduceRows ((typedBasis rows).map pivotBits) (rowBits (v,(0 : Fin 0 → ZMod 2)))).1 = _
  rw [reduceRows_rowBits]
  change vectorBits (typedReduce (typedBasis rows) (v,0)).1 = _
  rw [typedBasis_canonLin]
  congr 2
  unfold rowSpan rows
  congr 1
  ext x
  simp

end MIPRE.Introspection.AuxiliaryCanonical
end

end

/- MIPRE.Foundations.Introspection.AuxiliarySourceQueries -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Executable source queries and matrix reconstruction

The clock is supplied once as unary data. Matrix reconstruction queries the
linear map on the standard basis and transposes those columns. All operations
are polynomial in the explicit clock, source text, and register length.
Correctness is used only after the prefix scan establishes the source
interface's attained-prefix premise.
-/

noncomputable section
namespace MIPRE.Introspection.AuxiliarySource
open Cost Cost.PolyTimeFun CL.Detyping.Program LowDegree.BinaryLinear

abbrev Context := Unary × Prog × ℕ × Bool × ℕ × BitStr

def budget : PolyTimeFun Context Unary := fst
def source : PolyTimeFun Context Prog := fst.comp snd
def index : PolyTimeFun Context ℕ := fst.comp (snd.comp snd)
def player : PolyTimeFun Context Bool := fst.comp (snd.comp (snd.comp snd))
def level : PolyTimeFun Context ℕ := fst.comp (snd.comp (snd.comp (snd.comp snd)))
def inputPrefix : PolyTimeFun Context BitStr := snd.comp (snd.comp (snd.comp (snd.comp snd)))

def queryInput (kind : ℕ) : PolyTimeFun (BitStr × Context) Data :=
  encoded.comp ((index.comp snd).pair ((const kind).pair ((player.comp snd).pair
    ((level.comp snd).pair ((inputPrefix.comp snd).pair fst)))))

def query (U : ClockedUniversalMachine) (kind : ℕ) : PolyTimeFun (BitStr × Context) Data :=
  (ClockedQuery.run U).comp ((budget.comp snd).pair ((source.comp snd).pair (queryInput kind)))

theorem query_apply (U : ClockedUniversalMachine) (kind : ℕ) (y : BitStr)
    (b : Unary) (S : Prog) (n : ℕ) (w : Bool) (j : ℕ) (u : BitStr) :
    query U kind (y, b, S, n, w, j, u) =
      clockedResult S (encode (n, kind, Player.ofBool w, j, u, y)) b.length := by
  cases w <;> rfl

/-- Read a returned bit string; malformed results also terminate. -/
def linear (U : ClockedUniversalMachine) : PolyTimeFun (BitStr × Context) BitStr :=
  readBits.comp (treeTail.comp (query U 2))

def factor (U : ClockedUniversalMachine) : PolyTimeFun Context BitStr :=
  (readBits.comp (treeTail.comp (query U 3))).comp ((const []).pair (PolyTimeFun.id _))

theorem linear_correct (U : ClockedUniversalMachine) (y v : BitStr)
    (b : Unary) (S : Prog) (n : ℕ) (w : Bool) (j : ℕ) (u : BitStr)
    (h : clockedResult S (encode (n, CL.Sampler.Query.linear (Player.ofBool w) j u y)) b.length =
      .cons (encode true) (encode v)) :
    linear U (y, b, S, n, w, j, u) = v := by
  simp only [linear, comp_apply, query_apply]
  change readBits (treeTail (clockedResult S
    (encode (n, CL.Sampler.Query.linear (Player.ofBool w) j u y)) b.length)) = v
  rw [h, treeTail_cons, readBits_encode]

theorem factor_correct (U : ClockedUniversalMachine) (v : BitStr)
    (b : Unary) (S : Prog) (n : ℕ) (w : Bool) (j : ℕ) (u : BitStr)
    (h : clockedResult S (encode (n, CL.Sampler.Query.factor (Player.ofBool w) j u)) b.length =
      .cons (encode true) (encode v)) :
    factor U (b, S, n, w, j, u) = v := by
  simp only [factor, comp_apply, pair_apply, const_apply, id_apply, query_apply]
  change readBits (treeTail (clockedResult S
    (encode (n, CL.Sampler.Query.factor (Player.ofBool w) j u)) b.length)) = v
  rw [h, treeTail_cons, readBits_encode]

/-- Collect the matrix using a polynomial number of source calls. -/
def matrix (U : ClockedUniversalMachine) : PolyTimeFun Context (List BitStr) :=
  let width := length.comp inputPrefix
  let columns := (mapWith (linear U)).comp
    ((identityBitsProg.comp width).pair (PolyTimeFun.id _))
  transposeBitsProg.comp (width.pair columns)

end MIPRE.Introspection.AuxiliarySource
end

end

/- MIPRE.Foundations.Introspection.RetainedFibre -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Retaining a classical fibre after twirling

The consistency marginal lets us retain the matching block of a nearby measurement.
An exactly consistent projective mirror moves the rightmost projector to the front,
where it is a contraction. No outcome-count factor enters the estimate.

Stated for a state model (Phase 4 of `planning/mipco-track.md`).
-/

noncomputable section

namespace MIPRE.Introspection

open Finset

set_option linter.unusedSectionVars false

variable {𝒞 : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] (Ψ : StateModel 𝒞)
  {Y A : Type*} [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A]

/-- Multiplication on the right by a projector is contractive when it has a commuting mirror. -/
theorem snorm_right_projector_le (P R E : 𝒞) (hRsa : star R = R) (hRid : R * R = R)
    (hPR : Ψ.π P Ψ.ψ = Ψ.π R Ψ.ψ) (hER : E * R = R * E) :
    Ψ.snorm (E * P) ^ 2 ≤ Ψ.snorm E ^ 2 := by
  have he : Ψ.snorm (E * P) = Ψ.snorm (R * E) := by
    simp only [StateModel.snorm, Op.snorm, map_mul, mul_apply_eq_comp, hPR]
    rw [← mul_apply_eq_comp, ← map_mul, hER, map_mul]
    rfl
  rw [he]
  have h := Ψ.snorm_mul_le (Ψ.bnd_one_of_isStarProjection ⟨hRid, hRsa⟩) E
  rw [one_mul] at h
  exact pow_le_pow_left₀ (Ψ.snorm_nonneg _) h 2


/-- A joint PVM element is unchanged by multiplication by its own first marginal. -/
theorem joint_mul_marginal {M : Y × A → 𝒞} (hM : IsPVMIn M) (y : Y) (a : A) :
    M (y, a) * (∑ b, M (y, b)) = M (y, a) := by
  rw [Finset.mul_sum]
  refine (Finset.sum_eq_single a ?_ ?_).trans (hM.idem (y, a))
  · intro b _ hba
    exact hM.orthogonal fun h => hba (Prod.mk.inj h).2.symm
  · intro h
    exact False.elim (h (mem_univ a))

/-- A row of a joint PVM is a column contraction. -/
theorem isColContraction_row {M : Y × A → 𝒞} (hM : IsPVMIn M) (y : Y) :
    Ψ.IsColContraction fun a => M (y, a) := by
  refine le_trans ?_ (Ψ.isColContraction_of_isPVMIn hM)
  rw [Fintype.sum_prod_type]
  exact Finset.single_le_sum
    (f := fun y' => ∑ a, star (Ψ.π (M (y', a))) * Ψ.π (M (y', a)))
    (fun y' _ => Finset.sum_nonneg fun a _ => star_mul_self_nonneg _) (Finset.mem_univ y)

/-- Keeping the matching target fibre costs twice the marginal error plus twice the original
error. -/
theorem retained_fibre_dist (M T : Y × A → 𝒞) (P R : Y → 𝒞) (hM : IsPVMIn M) (hR : IsPVMIn R)
    (hPR : ∀ y, Ψ.π (P y) Ψ.ψ = Ψ.π (R y) Ψ.ψ)
    (hMR : ∀ y a, M (y, a) * R y = R y * M (y, a))
    (hTR : ∀ y a, T (y, a) * R y = R y * T (y, a)) :
    (∑ p : Y × A, Ψ.snorm (M p - T p * P p.1) ^ 2) ≤
      2 * (∑ y, Ψ.snorm ((∑ a, M (y, a)) - P y) ^ 2) +
      2 * (∑ p : Y × A, Ψ.snorm (M p - T p) ^ 2) := by
  have hfirst y : (∑ a, Ψ.snorm (M (y, a) - M (y, a) * P y) ^ 2) ≤
      Ψ.snorm ((∑ a, M (y, a)) - P y) ^ 2 := by
    have he a : M (y, a) - M (y, a) * P y = M (y, a) * ((∑ b, M (y, b)) - P y) := by
      rw [mul_sub, joint_mul_marginal hM]
    simp_rw [he]
    exact Ψ.sum_snorm_sq_mul_le _ (isColContraction_row Ψ hM y) _
  have hfirstSum := Finset.sum_le_sum fun y (_ : y ∈ univ) => hfirst y
  rw [sum_prod_eq] at hfirstSum
  have hsecond : (∑ p : Y × A, Ψ.snorm (M p * P p.1 - T p * P p.1) ^ 2) ≤
      ∑ p : Y × A, Ψ.snorm (M p - T p) ^ 2 := by
    apply Finset.sum_le_sum
    intro p _
    rw [← sub_mul]
    apply snorm_right_projector_le Ψ _ (R p.1) _ (hR.star_eq p.1) (hR.idem p.1) (hPR p.1)
    rw [sub_mul, hMR p.1 p.2, hTR p.1 p.2, mul_sub]
  have htri := Ψ.sum_snorm_sq_triangle univ M (fun p => M p * P p.1) (fun p => T p * P p.1)
  linarith

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.BlockRetention -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Completing the matching blocks of a twirled measurement

In a bipartite model whose first player's algebra carries a register, `Matrix V V 𝒜` (Phase 4 of
`planning/mipco-track.md`): a register operator `P` is `smulKron 1 P`, and a register projection
`P` with an ancilla operator `X` is `smulKron X P`.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Matrix Classical
open scoped ComplexOrder MatrixOrder

set_option linter.unusedSectionVars false

variable {V Y A : Type*} [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y]
  [Fintype A] [DecidableEq A]
variable {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] [PartialOrder 𝒜]
  [StarOrderedRing 𝒜] [StarProper 𝒜]

/-- Read a projective register, then use the POVM selected by its outcome on the ancilla. -/
def controlledPOVM (P : Y → Matrix V V ℂ) (hP : IsPVM P) (Q : Y → POVMIn A 𝒜) :
    POVMIn (Y × A) (Matrix V V 𝒜) where
  mats p := ⟨smulKron ((Q p.1).op p.2) (P p.1), by
    rw [selfAdjoint.mem_iff, star_smulKron, (Q p.1).star_op, ← star_eq_conjTranspose,
      hP.toIn.star_eq]⟩
  nonneg p := Subtype.coe_le_coe.mp (smulKron_nonneg_of_proj ((Q p.1).op_nonneg p.2)
    (by rw [hP.isSelfAdjoint, hP.idem]))
  normalized := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    change (∑ p : Y × A, smulKron ((Q p.1).op p.2) (P p.1)) = 1
    rw [Fintype.sum_prod_type]
    simp_rw [← smulKron_sum_left, POVMIn.sum_op, ← smulKron_sum_right, hP.sum_eq_one,
      smulKron_one_one]

theorem controlledPOVM_op (P : Y → Matrix V V ℂ) (hP : IsPVM P) (Q : Y → POVMIn A 𝒜)
    (p : Y × A) : (controlledPOVM P hP Q).op p = smulKron ((Q p.1).op p.2) (P p.1) := rfl

omit [StarModule ℂ 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜] in
/-- Multiplication by a readout projector retains exactly its own block. -/
theorem sum_blocks_mul_readout (P : Y → Matrix V V ℂ) (hP : IsPVM P) (Q : Y → 𝒜) (y : Y) :
    (∑ z, smulKron (Q z) (P z)) * smulKron 1 (P y) = smulKron (Q y) (P y) := by
  rw [Finset.sum_mul]
  simp_rw [smulKron_mul, mul_one, hP.mul_eq_ite]
  rw [Finset.sum_eq_single y]
  · simp
  · intro z _ hzy
    simp [hzy, smulKron_zero_right]
  · simp

omit [StarModule ℂ 𝒜] [StarProper 𝒜] in
/-- Every individual joint element is below the marginal that forgets its first outcome. -/
theorem joint_le_second_marginal (Q : POVMIn (Y × A) 𝒜) (y : Y) (a : A) :
    Q.op (y, a) ≤ (Q.map Prod.snd).op a := by
  rw [POVMIn.map_op]
  exact Finset.single_le_sum (fun p _ => Q.op_nonneg p) (by simp)

/-- The matching block is positive and dominated by the controlled marginal POVM. -/
theorem retained_block_le_completion (P : Y → Matrix V V ℂ) (hP : IsPVM P)
    (Q : Y → POVMIn (Y × A) 𝒜) (p : Y × A) :
    smulKron ((Q p.1).op p) (P p.1) ≤
      (controlledPOVM P hP (fun y => (Q y).map Prod.snd)).op p := by
  rw [controlledPOVM_op]
  apply sub_nonneg.mp
  rw [smulKron_sub_left]
  exact smulKron_nonneg_of_proj (sub_nonneg.mpr (joint_le_second_marginal (Q p.1) p.1 p.2))
    (by rw [hP.isSelfAdjoint, hP.idem])

variable {𝒞 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]

omit [StarModule ℂ 𝒜] [StarProper 𝒜] in
/-- Retain the matching ancillary block, using the exactly consistent mirror readout. -/
theorem block_retention_precompletion (Ψ : BipartiteModel 𝒞 (Matrix V V 𝒜) ℬ)
    (M : Y × A → Matrix V V 𝒜) (hM : IsPVMIn M)
    (P : Y → Matrix V V ℂ) (hP : IsPVM P) (Q : Y → POVMIn (Y × A) 𝒜)
    (R : Y → ℬ) (hR : IsPVMIn R)
    (hPR : ∀ y, Ψ.π (Ψ.πA (smulKron 1 (P y))) Ψ.ψ = Ψ.π (Ψ.πB (R y)) Ψ.ψ) :
    (∑ p : Y × A, Ψ.stateSqNorm (M p - smulKron ((Q p.1).op p) (P p.1))) ≤
      2 * (∑ y, Ψ.stateSqNorm ((∑ a, M (y, a)) - smulKron 1 (P y))) +
      2 * (∑ p : Y × A, Ψ.stateSqNorm (M p - ∑ z, smulKron ((Q z).op p) (P z))) := by
  have h := retained_fibre_dist Ψ.toStateModel (fun p => Ψ.πA (M p))
    (fun p => Ψ.πA (∑ z, smulKron ((Q z).op p) (P z))) (fun y => Ψ.πA (smulKron 1 (P y)))
    (fun y => Ψ.πB (R y)) (hM.map Ψ.πA) (hR.map Ψ.πB) hPR
    (fun y a => (Ψ.commute _ _).eq) (fun y a => (Ψ.commute _ _).eq)
  simp only [← map_mul, sum_blocks_mul_readout P hP, ← map_sub, ← map_sum] at h
  simpa only [BipartiteModel.stateSqNorm, BipartiteModel.stateNorm] using h

/-- Complete the retained blocks after averaging questions; the result is an actual family of
POVMs. -/
theorem block_retention_dist_avg {X : Type*} [Fintype X]
    (D : X → ℝ) (hD0 : ∀ x, 0 ≤ D x) (hD1 : ∑ x, D x = 1)
    (Ψ : BipartiteModel 𝒞 (Matrix V V 𝒜) ℬ) (hΨ : ‖Ψ.ψ‖ = 1)
    (M : X → Y × A → Matrix V V 𝒜) (hM : ∀ x, IsPVMIn (M x))
    (P : X → Y → Matrix V V ℂ) (hP : ∀ x, IsPVM (P x))
    (Q : X → Y → POVMIn (Y × A) 𝒜) (R : X → Y → ℬ) (hR : ∀ x, IsPVMIn (R x))
    (hPR : ∀ x y, Ψ.π (Ψ.πA (smulKron 1 (P x y))) Ψ.ψ = Ψ.π (Ψ.πB (R x y)) Ψ.ψ)
    {δ : ℝ} (hclose : ∑ x, D x *
      (2 * (∑ y, Ψ.stateSqNorm ((∑ a, M x (y, a)) - smulKron 1 (P x y))) +
       2 * (∑ p : Y × A, Ψ.stateSqNorm (M x p - ∑ z, smulKron ((Q x z).op p) (P x z)))) ≤ δ) :
    (∑ x, D x * ∑ p : Y × A, Ψ.stateSqNorm
      (M x p - smulKron (((Q x p.1).map Prod.snd).op p.2) (P x p.1))) ≤
      2 * δ + 4 * Real.sqrt δ := by
  let Bb x (p : Y × A) := smulKron ((Q x p.1).op p) (P x p.1)
  let Cc x := controlledPOVM (P x) (hP x) (fun y => (Q x y).map Prod.snd)
  have hret := Finset.sum_le_sum fun x (_ : x ∈ univ) =>
    mul_le_mul_of_nonneg_left
      (block_retention_precompletion Ψ (M x) (hM x) (P x) (hP x) (Q x) (R x) (hR x)
        (hPR x)) (hD0 x)
  have hret' : ∑ x, D x * ∑ p : Y × A, Ψ.snorm (Ψ.πA (M x p) - Ψ.πA (Bb x p)) ^ 2 ≤ δ := by
    simpa only [← map_sub, Bb, BipartiteModel.stateSqNorm, BipartiteModel.stateNorm] using
      hret.trans hclose
  have h := submeasurement_completion_dist_avg Ψ.toStateModel D hD0 hD1 hΨ
    (fun x p => Ψ.πA (M x p)) (fun x p => Ψ.πA (Bb x p))
    (fun x p => Ψ.πA ((Cc x).op p)) (fun x => (hM x).map Ψ.πA)
    (fun x p => Ψ.π_πA_nonneg (smulKron_nonneg_of_proj ((Q x p.1).op_nonneg p)
      (by rw [(hP x).isSelfAdjoint, (hP x).idem])))
    (fun x p => Ψ.π_πA_nonneg ((Cc x).op_nonneg p))
    (fun x => by rw [← map_sum, POVMIn.sum_op, map_one])
    (fun x p => OrderHomClass.mono (Ψ.π.comp Ψ.πA)
      (retained_block_le_completion (P x) (hP x) (Q x) p)) hret'
  simpa only [← map_sub, BipartiteModel.stateSqNorm, BipartiteModel.stateNorm,
    Cc, controlledPOVM_op] using h

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.PauliMixing -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Pauli mixing with a retained classical fibre

The sampled register has a fixed coordinate presentation, with arbitrary auxiliary systems.
The output consists of actual ancillary POVMs. Consistency and the two readout commutator
errors control the squared state distance by an explicit square-root estimate.

In the register model (Phase 4 of `planning/mipco-track.md`): the EPR state on the sampled
register adjoined to an ancillary model `Ξ`, `Ξ.reg (Fin n → F)`; the output POVMs are in the
ancilla's algebra.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Matrix Weyl Classical

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [StarModule ℂ ℬ]

/-- Sum of the commutator errors against a linear-map readout, over all outcomes and fibres. -/
def readoutCommutatorError {B : Type*} [Fintype B]
    (Ψ : BipartiteModel 𝒞 (Matrix (Fin n → F) (Fin n → F) 𝒜) ℬ)
    (M : B → Matrix (Fin n → F) (Fin n → F) 𝒜)
    (w : (Fin n → F) → Matrix (Fin n → F) (Fin n → F) ℂ)
    (L : (Fin n → F) →ₗ[F] (Fin n → F)) : ℝ :=
  ∑ a, ∑ y : Fin n → F, Ψ.stateSqNorm
    (M a * smulKron 1 (synOf w L y) - smulKron 1 (synOf w L y) * M a)

/-- The first marginal's consistency error with the retained `Z` readout. -/
def readoutMarginalError (L : (Fin n → F) →ₗ[F] (Fin n → F))
    (Ψ : BipartiteModel 𝒞 (Matrix (Fin n → F) (Fin n → F) 𝒜) ℬ)
    (M : (Fin n → F) × A → Matrix (Fin n → F) (Fin n → F) 𝒜) : ℝ :=
  ∑ y, Ψ.stateSqNorm ((∑ a, M (y, a)) - smulKron 1 (synOf wZ L y))

variable [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜]

/-- The error before completing the retained submeasurement: coefficients `2, 8, 8`. -/
def mixingError (L : (Fin n → F) →ₗ[F] (Fin n → F)) (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (M : POVMIn ((Fin n → F) × A) (Matrix (Fin n → F) (Fin n → F) 𝒜)) : ℝ :=
  2 * readoutMarginalError L (Ξ.reg (Fin n → F)) M.op +
  8 * readoutCommutatorError (Ξ.reg (Fin n → F)) M.op wZ LinearMap.id +
  8 * readoutCommutatorError (Ξ.reg (Fin n → F)) M.op wX (CL.lperp L)

/-- Every term entering the mixing error is a squared norm. -/
theorem mixingError_nonneg (L : (Fin n → F) →ₗ[F] (Fin n → F)) (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (M : POVMIn ((Fin n → F) × A) (Matrix (Fin n → F) (Fin n → F) 𝒜)) :
    0 ≤ mixingError L Ξ M := by
  unfold mixingError readoutMarginalError readoutCommutatorError BipartiteModel.stateSqNorm
  positivity

/-- Pauli mixing produces normalized POVMs on the ancilla at every retained fibre. -/
theorem exists_pauli_mixing (L : (Fin n → F) →ₗ[F] (Fin n → F))
    (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (hΞ : ‖Ξ.ψ‖ = 1)
    (M : POVMIn ((Fin n → F) × A) (Matrix (Fin n → F) (Fin n → F) 𝒜)) (hM : IsPVMIn M.op) :
    ∃ Q : (Fin n → F) → POVMIn A 𝒜,
      (∑ p : (Fin n → F) × A, (Ξ.reg (Fin n → F)).stateSqNorm
        (M.op p - smulKron ((Q p.1).op p.2) (synOf wZ L p.1))) ≤
      2 * mixingError L Ξ M + 4 * Real.sqrt (mixingError L Ξ M) := by
  obtain ⟨Q, hQ⟩ := linear_twirl_povm L M
  have hdist := pauli_twirl_readout_dist_le L Ξ M
  have hswap : (∑ p : (Fin n → F) × A, (Ξ.reg (Fin n → F)).stateSqNorm
      (M.op p - ∑ z, smulKron ((Q z).op p) (synOf wZ L z))) =
      ∑ p : (Fin n → F) × A, (Ξ.reg (Fin n → F)).stateSqNorm
        (averageX L.ker (dephaseZ (M.op p)) - M.op p) := by
    apply Finset.sum_congr rfl
    intro p _
    rw [← hQ p, BipartiteModel.stateSqNorm_sub_comm]
  have hclose : 2 * (∑ y : Fin n → F, (Ξ.reg (Fin n → F)).stateSqNorm
      ((∑ a, M.op (y, a)) - smulKron 1 (synOf wZ L y))) +
      2 * (∑ p : (Fin n → F) × A, (Ξ.reg (Fin n → F)).stateSqNorm
        (M.op p - ∑ z, smulKron ((Q z).op p) (synOf wZ L z))) ≤ mixingError L Ξ M := by
    rw [hswap]
    unfold mixingError readoutMarginalError readoutCommutatorError
    linarith
  have hP := linear_measurement_isPVM wZ isWeylFamily_wZ L
  have h := block_retention_dist_avg (fun _ : Unit => (1 : ℝ)) (by simp) (by simp)
    (Ξ.reg (Fin n → F)) (by rw [Ξ.norm_reg_ψ, hΞ]) (fun _ p => M.op p) (fun _ => hM)
    (fun _ => synOf wZ L) (fun _ => hP)
    (fun _ => Q) (fun _ y => smulKron (1 : ℬ) (synOf wZ L y))
    (fun _ => hP.toIn.smulKron_one)
    (fun _ y => reg_readout_mirror Ξ L y)
    (by simpa only [Finset.univ_unique, Finset.sum_singleton, one_mul] using hclose)
  refine ⟨fun y => (Q y).map Prod.snd, ?_⟩
  simpa only [Finset.univ_unique, Finset.sum_singleton, one_mul] using h

/-- Question averaging costs no dimension factor and moves the error inside one square root. -/
theorem exists_pauli_mixing_avg {X : Type*} [Fintype X]
    (D : X → ℝ) (hD0 : ∀ x, 0 ≤ D x) (hD1 : ∑ x, D x = 1)
    (L : X → (Fin n → F) →ₗ[F] (Fin n → F)) (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (hΞ : ‖Ξ.ψ‖ = 1)
    (M : X → POVMIn ((Fin n → F) × A) (Matrix (Fin n → F) (Fin n → F) 𝒜))
    (hM : ∀ x, IsPVMIn (M x).op)
    {δ : ℝ} (hδ : ∑ x, D x * mixingError (L x) Ξ (M x) ≤ δ) :
    ∃ Q : X → (Fin n → F) → POVMIn A 𝒜,
      (∑ x, D x * ∑ p : (Fin n → F) × A, (Ξ.reg (Fin n → F)).stateSqNorm
        ((M x).op p - smulKron ((Q x p.1).op p.2) (synOf wZ (L x) p.1))) ≤
      2 * δ + 4 * Real.sqrt δ := by
  choose Q hQ using fun x => exists_pauli_mixing (L x) Ξ hΞ (M x) (hM x)
  refine ⟨Q, ?_⟩
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ univ) =>
    mul_le_mul_of_nonneg_left (hQ x) (hD0 x)
  have hroot := (sum_weighted_sqrt_le D (fun x => mixingError (L x) Ξ (M x)) hD0 hD1
    (fun x => mixingError_nonneg (L x) Ξ (M x))).trans (Real.sqrt_le_sqrt hδ)
  have heq : (∑ x, D x * (2 * mixingError (L x) Ξ (M x) +
      4 * Real.sqrt (mixingError (L x) Ξ (M x)))) =
      2 * (∑ x, D x * mixingError (L x) Ξ (M x)) +
      4 * ∑ x, D x * Real.sqrt (mixingError (L x) Ξ (M x)) := by
    simp only [mul_add, Finset.sum_add_distrib, mul_left_comm (b := (2 : ℝ)),
      mul_left_comm (b := (4 : ℝ)), ← Finset.mul_sum]
  rw [heq] at hsum
  linarith

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.VaryingPauliMixing -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Pauli mixing in question-dependent coordinate presentations

The number of sampled coordinates and both ancillary spaces can depend on the
question. This is the form used after splitting a retained register from its
complement. The register's ambient embeddings are not part of this statement.

In a bipartite model (Phase 4 of `planning/mipco-track.md`) the ancillary state of each question
is a model `Ξ x`, over algebras that may depend on the question too.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Matrix Weyl Classical

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A] {n : X → ℕ}
  {𝒞 𝒜 ℬ : X → Type*} [∀ x, Ring (𝒞 x)] [∀ x, StarRing (𝒞 x)] [∀ x, Algebra ℂ (𝒞 x)]
  [∀ x, Ring (𝒜 x)] [∀ x, StarRing (𝒜 x)] [∀ x, Algebra ℂ (𝒜 x)] [∀ x, StarModule ℂ (𝒜 x)]
  [∀ x, PartialOrder (𝒜 x)] [∀ x, StarOrderedRing (𝒜 x)] [∀ x, StarProper (𝒜 x)]
  [∀ x, Ring (ℬ x)] [∀ x, StarRing (ℬ x)] [∀ x, Algebra ℂ (ℬ x)] [∀ x, StarModule ℂ (ℬ x)]

/-- Averaged mixing when the retained register and its complement vary with the question. -/
theorem exists_pauli_mixing_varying
    (D : X → ℝ) (hD0 : ∀ x, 0 ≤ D x) (hD1 : ∑ x, D x = 1)
    (L : (x : X) → (Fin (n x) → F) →ₗ[F] (Fin (n x) → F))
    (Ξ : (x : X) → BipartiteModel (𝒞 x) (𝒜 x) (ℬ x)) (hΞ : ∀ x, ‖(Ξ x).ψ‖ = 1)
    (M : (x : X) → POVMIn ((Fin (n x) → F) × A) (Matrix (Fin (n x) → F) (Fin (n x) → F) (𝒜 x)))
    (hM : ∀ x, IsPVMIn (M x).op)
    {δ : ℝ} (hδ : ∑ x, D x * mixingError (L x) (Ξ x) (M x) ≤ δ) :
    ∃ Q : (x : X) → (Fin (n x) → F) → POVMIn A (𝒜 x),
      (∑ x, D x * ∑ p : (Fin (n x) → F) × A, ((Ξ x).reg (Fin (n x) → F)).stateSqNorm
        ((M x).op p - smulKron ((Q x p.1).op p.2) (synOf wZ (L x) p.1))) ≤
      2 * δ + 4 * Real.sqrt δ := by
  choose Q hQ using fun x => exists_pauli_mixing (L x) (Ξ x) (hΞ x) (M x) (hM x)
  refine ⟨Q, ?_⟩
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ univ) =>
    mul_le_mul_of_nonneg_left (hQ x) (hD0 x)
  have hroot := (sum_weighted_sqrt_le D (fun x => mixingError (L x) (Ξ x) (M x)) hD0 hD1
    (fun x => mixingError_nonneg (L x) (Ξ x) (M x))).trans (Real.sqrt_le_sqrt hδ)
  have heq : (∑ x, D x * (2 * mixingError (L x) (Ξ x) (M x) +
      4 * Real.sqrt (mixingError (L x) (Ξ x) (M x)))) =
      2 * (∑ x, D x * mixingError (L x) (Ξ x) (M x)) +
      4 * ∑ x, D x * Real.sqrt (mixingError (L x) (Ξ x) (M x)) := by
    simp only [mul_add, Finset.sum_add_distrib, mul_left_comm (b := (2 : ℝ)),
      mul_left_comm (b := (4 : ℝ)), ← Finset.mul_sum]
  rw [heq] at hsum
  linarith

/-- A convenient universal constant for three error hypotheses bounded by `ε ≤ 1`. -/
theorem mixing_error_sqrt_bound {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    2 * (18 * ε) + 4 * Real.sqrt (18 * ε) ≤ 56 * Real.sqrt ε := by
  have hroot0 := Real.sqrt_nonneg ε
  have hroot1 := Real.sq_sqrt hε0
  have hroot18 := Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 18) hε0)
  have hle : ε ≤ Real.sqrt ε := by nlinarith [sq_nonneg (Real.sqrt ε - 1)]
  have h18 : Real.sqrt (18 * ε) ≤ 5 * Real.sqrt ε := by
    nlinarith [Real.sqrt_nonneg (18 * ε)]
  linarith

/-- The three readout hypotheses yield a dimension-independent `56 sqrt ε` bound. -/
theorem exists_pauli_mixing_sqrt
    (D : X → ℝ) (hD0 : ∀ x, 0 ≤ D x) (hD1 : ∑ x, D x = 1)
    (L : (x : X) → (Fin (n x) → F) →ₗ[F] (Fin (n x) → F))
    (Ξ : (x : X) → BipartiteModel (𝒞 x) (𝒜 x) (ℬ x)) (hΞ : ∀ x, ‖(Ξ x).ψ‖ = 1)
    (M : (x : X) → POVMIn ((Fin (n x) → F) × A) (Matrix (Fin (n x) → F) (Fin (n x) → F) (𝒜 x)))
    (hM : ∀ x, IsPVMIn (M x).op)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hmarg : ∑ x, D x * readoutMarginalError (L x) ((Ξ x).reg (Fin (n x) → F)) (M x).op ≤ ε)
    (hZ : ∑ x, D x * readoutCommutatorError ((Ξ x).reg (Fin (n x) → F)) (M x).op wZ
      LinearMap.id ≤ ε)
    (hX : ∑ x, D x * readoutCommutatorError ((Ξ x).reg (Fin (n x) → F)) (M x).op wX
      (CL.lperp (L x)) ≤ ε) :
    ∃ Q : (x : X) → (Fin (n x) → F) → POVMIn A (𝒜 x),
      (∑ x, D x * ∑ p : (Fin (n x) → F) × A, ((Ξ x).reg (Fin (n x) → F)).stateSqNorm
        ((M x).op p - smulKron ((Q x p.1).op p.2) (synOf wZ (L x) p.1))) ≤
      56 * Real.sqrt ε := by
  have hδ : ∑ x, D x * mixingError (L x) (Ξ x) (M x) ≤ 18 * ε := by
    simp only [mixingError, mul_add, Finset.sum_add_distrib,
      mul_left_comm (b := (2 : ℝ)), mul_left_comm (b := (8 : ℝ)), ← Finset.mul_sum]
    linarith
  obtain ⟨Q, hQ⟩ := exists_pauli_mixing_varying D hD0 hD1 L Ξ hΞ M hM hδ
  exact ⟨Q, hQ.trans (mixing_error_sqrt_bound hε0 hε1)⟩

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.RegisterTransport -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Transporting finite register operators and their state distances

All transports below are explicit permutations of computational basis labels.
In particular they preserve positivity, projectivity and squared state norms.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Matrix Classical
open scoped Kronecker ComplexOrder MatrixOrder

set_option linter.unusedSectionVars false

variable {I J K L A : Type*}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
  [Fintype A] [DecidableEq A]

/-- Pull an operator back along a bijective labelling of the basis. -/
def registerOp (e : I ≃ J) (M : Matrix J J ℂ) : Matrix I I ℂ :=
  M.submatrix e e

@[simp] theorem registerOp_apply (e : I ≃ J) (M : Matrix J J ℂ) (i j : I) :
    registerOp e M i j = M (e i) (e j) := rfl

@[simp] theorem registerOp_one (e : I ≃ J) : registerOp e (1 : Matrix J J ℂ) = 1 :=
  Matrix.submatrix_one_equiv e

@[simp] theorem registerOp_sub (e : I ≃ J) (M N : Matrix J J ℂ) :
    registerOp e (M - N) = registerOp e M - registerOp e N := rfl

@[simp] theorem registerOp_mul (e : I ≃ J) (M N : Matrix J J ℂ) :
    registerOp e (M * N) = registerOp e M * registerOp e N := by
  exact (Matrix.submatrix_mul_equiv M N e e e).symm

@[simp] theorem registerOp_sum (e : I ≃ J) (M : A → Matrix J J ℂ) :
    registerOp e (∑ a, M a) = ∑ a, registerOp e (M a) := by
  ext i j
  simp only [registerOp_apply, Matrix.sum_apply]

@[simp] theorem registerOp_conjTranspose (e : I ≃ J) (M : Matrix J J ℂ) :
    registerOp e Mᴴ = (registerOp e M)ᴴ := rfl

@[simp] theorem registerOp_symm (e : I ≃ J) (M : Matrix I I ℂ) :
    registerOp e (registerOp e.symm M) = M := by
  ext i j
  simp only [registerOp_apply, Equiv.symm_apply_apply]

@[simp] theorem registerOp_inv (e : I ≃ J) (M : Matrix J J ℂ) :
    registerOp e.symm (registerOp e M) = M := registerOp_symm e.symm M

/-- Positivity is preserved without changing any eigenvalues. -/
theorem registerOp_posSemidef (e : I ≃ J) {M : Matrix J J ℂ} (hM : M.PosSemidef) :
    (registerOp e M).PosSemidef := hM.submatrix e

/-- A projective measurement remains projective after permuting its basis. -/
theorem registerOp_isPVM (e : I ≃ J) {M : A → Matrix J J ℂ} (hM : IsPVM M) :
    IsPVM (fun a => registerOp e (M a)) where
  isSelfAdjoint a := by rw [← registerOp_conjTranspose, hM.isSelfAdjoint]
  idem a := by rw [← registerOp_mul, hM.idem]
  sum_eq_one := by rw [← registerOp_sum, hM.sum_eq_one, registerOp_one]

/-- Transport the actual normalized positive measurement, rather than only its matrices. -/
def registerPOVM (e : I ≃ J) (M : POVM A J) : POVM A I where
  mats a := ⟨registerOp e (M.mats a).val, by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    exact (registerOp_posSemidef e
      (Matrix.nonneg_iff_posSemidef.mp (Subtype.coe_le_coe.mpr (M.nonneg a)))).isHermitian⟩
  nonneg a := by
    change (0 : Matrix I I ℂ) ≤ registerOp e (M.mats a).val
    exact Matrix.nonneg_iff_posSemidef.mpr (registerOp_posSemidef e
      (Matrix.nonneg_iff_posSemidef.mp (Subtype.coe_le_coe.mpr (M.nonneg a))))
  normalized := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    change (∑ a, registerOp e (M.mats a).val) = 1
    rw [← registerOp_sum]
    have hM : (∑ a, (M.mats a).val) = (1 : Matrix J J ℂ) := by
      simpa only [AddSubmonoidClass.coe_finsetSum, selfAdjoint.val_one] using
        congrArg Subtype.val M.normalized
    rw [hM, registerOp_one]

@[simp] theorem registerPOVM_mats (e : I ≃ J) (M : POVM A J) (a : A) :
    ((registerPOVM e M).mats a).val = registerOp e (M.mats a).val := rfl

/-- A computational-basis permutation preserves the Euclidean norm. -/
theorem norm_evec_comp_equiv (e : I ≃ J) (v : J → ℂ) :
    ‖evec (v ∘ e)‖ = ‖evec v‖ := by
  simp only [evec, EuclideanSpace.norm_eq]
  congr 1
  exact Equiv.sum_comp e (fun j => ‖v j‖ ^ 2)

/-- Simultaneous matrix and vector reindexing commutes with matrix application. -/
theorem registerOp_mulVec (e : I ≃ J) (M : Matrix J J ℂ) (v : J → ℂ) :
    registerOp e M *ᵥ (v ∘ e) = (M *ᵥ v) ∘ e := by
  funext i
  exact Equiv.sum_comp e (fun j => M (e i) j * v j)

theorem registerOp_kronecker (e : I ≃ J) (f : K ≃ L)
    (M : Matrix J J ℂ) (N : Matrix L L ℂ) :
    registerOp (e.prodCongr f) (M ⊗ₖ N) = registerOp e M ⊗ₖ registerOp f N := rfl

/-- State distances are unchanged by independent permutations of the two parties. -/
theorem stateSqNorm_registerOp (e : I ≃ J) (f : K ≃ L)
    (ψ : J × L → ℂ) (M : Matrix J J ℂ) :
    stateSqNorm (ψ ∘ e.prodCongr f) (registerOp e M) = stateSqNorm ψ M := by
  unfold stateSqNorm stateNorm stateVec
  change ‖evec _‖ ^ 2 = ‖evec _‖ ^ 2
  rw [← registerOp_one f, ← registerOp_kronecker, registerOp_mulVec, norm_evec_comp_equiv]

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.RegisterEPR -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Splitting the maximally entangled state along computational registers -/

noncomputable section

namespace MIPRE.Introspection

open Finset Matrix Classical
open scoped Kronecker

set_option linter.unusedSectionVars false

variable {I J R H K : Type*}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype R] [DecidableEq R] [Fintype H] [DecidableEq H]
  [Fintype K] [DecidableEq K]

/-- EPR together with the original ancillary state, in the original basis. -/
def registerState (I : Type*) [Fintype I] [DecidableEq I] (ξ : H × K → ℂ) :
    (I × H) × (I × K) → ℂ := expVec (registerEPR I) ξ

/-- Split a local basis and keep the original ancilla last. -/
def registerParty (e : I ≃ J × R) (H : Type*) : I × H ≃ J × (R × H) :=
  (e.prodCongr (Equiv.refl H)).trans (Equiv.prodAssoc J R H)

/-- The EPR factorization under the actual party-wise register permutation. -/
theorem registerState_split (e : I ≃ J × R) (ξ : H × K → ℂ) :
    registerState I ξ =
      registerState J (registerState R ξ) ∘
        (registerParty e H).prodCongr (registerParty e K) := by
  have h := registerEPR_equiv e
  rw [registerEPR_prod] at h
  funext p
  have hp := congrFun h (p.1.1, p.2.1)
  change registerEPR I (p.1.1, p.2.1) * ξ (p.1.2, p.2.2) =
    registerEPR J ((e p.1.1).1, (e p.2.1).1) *
      (registerEPR R ((e p.1.1).2, (e p.2.1).2) * ξ (p.1.2, p.2.2))
  rw [← hp]
  exact mul_assoc _ _ _

/-- The complementary register is moved behind the original auxiliary register. -/
def registerOutside (e : I ≃ J × R) (H : Type*) : I × H ≃ (J × H) × R :=
  ((registerParty e H).trans
    ((Equiv.refl J).prodCongr (Equiv.prodComm R H))).trans (Equiv.prodAssoc J H R).symm

/-- Put a local operator on the first register, leaving the complement untouched. -/
def registerExtend (e : I ≃ J × R) (M : Matrix (J × H) (J × H) ℂ) :
    Matrix (I × H) (I × H) ℂ :=
  registerOp (registerOutside e H) (M ⊗ₖ (1 : Matrix R R ℂ))

@[simp] theorem registerExtend_sub (e : I ≃ J × R)
    (M N : Matrix (J × H) (J × H) ℂ) :
    registerExtend e (M - N) = registerExtend e M - registerExtend e N := by
  ext i j
  simp only [registerExtend, registerOp_apply, Matrix.kroneckerMap_apply, Matrix.sub_apply]
  ring

@[simp] theorem registerExtend_mul (e : I ≃ J × R)
    (M N : Matrix (J × H) (J × H) ℂ) :
    registerExtend e (M * N) = registerExtend e M * registerExtend e N := by
  unfold registerExtend
  rw [← registerOp_mul, ← Matrix.mul_kronecker_mul, one_mul]

@[simp] theorem registerExtend_sum {A : Type*} [Fintype A] (e : I ≃ J × R)
    (M : A → Matrix (J × H) (J × H) ℂ) :
    registerExtend e (∑ a, M a) = ∑ a, registerExtend e (M a) := by
  ext i j
  simp only [registerExtend, registerOp_apply, Matrix.kroneckerMap_apply,
    Matrix.sum_apply, Finset.sum_mul]

/-- Extending a local operator by identity on complementary EPR coordinates costs no error. -/
theorem stateSqNorm_registerExtend [Nonempty R] (e : I ≃ J × R)
    (ξ : H × K → ℂ) (M : Matrix (J × H) (J × H) ℂ) :
    stateSqNorm (registerState I ξ) (registerExtend e M) =
      stateSqNorm (registerState J ξ) M := by
  let a := registerOutside e H
  let b := registerOutside e K
  have hstate : registerState I ξ =
      expVec (registerState J ξ) (registerEPR R) ∘ a.prodCongr b := by
    rw [registerState_split e ξ]
    funext p
    change registerEPR J ((e p.1.1).1, (e p.2.1).1) *
        (registerEPR R ((e p.1.1).2, (e p.2.1).2) * ξ (p.1.2, p.2.2)) =
      (registerEPR J ((e p.1.1).1, (e p.2.1).1) * ξ (p.1.2, p.2.2)) *
        registerEPR R ((e p.1.1).2, (e p.2.1).2)
    ring
  change stateSqNorm (registerState I ξ) (registerOp a (M ⊗ₖ (1 : Matrix R R ℂ))) = _
  rw [hstate, stateSqNorm_registerOp a b, stateSqNorm_expVec_kron, stateSqNorm_one_eq,
    registerEPR_norm, one_pow, mul_one]

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.Readout -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Exact classical readout of an EPR register

The last step of introspection reads the two original questions from the same
uniform EPR seed. This works for arbitrary question maps, in particular for
conditionally linear maps; linearity of the complete map is not required.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Matrix Classical
open scoped Kronecker

variable {I X Y : Type*} [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

set_option linter.unusedSectionVars false

/-- The computational-basis projector onto a fibre of a question map. -/
def readout (f : I → X) (x : X) : Matrix I I ℂ :=
  diagonal fun i => if f i = x then 1 else 0

/-- Reading a function of a classical basis label is a projective measurement. -/
theorem readout_isPVM (f : I → X) : IsPVM (readout f) where
  isSelfAdjoint x := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hf : f i = x <;> simp [readout, hf]
    · simp [readout, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  idem x := by
    rw [readout, diagonal_mul_diagonal]
    congr 1
    funext i
    split_ifs <;> simp
  sum_eq_one := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [readout, Matrix.sum_apply]
    · simp [readout, Matrix.sum_apply, hij]

/-- EPR readouts have exactly the pushforward of the common uniform seed law. -/
theorem bornProb_registerEPR_readout (f : I → X) (g : I → Y) (x : X) (y : Y) :
    bornProb (registerEPR I) (readout f x) (readout g y) = SampledGame.dist f g x y := by
  have hs : ((Real.sqrt (Fintype.card I) : ℝ)⁻¹) ^ 2 =
      (Fintype.card I : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [bornProb, readout, readout, diagonal_kronecker_diagonal, dotProduct, Complex.re_sum]
  simp only [mulVec_diagonal]
  have ht (i j : I) :
      (star (registerEPR I (i, j)) *
        (((if f i = x then (1 : ℂ) else 0) * (if g j = y then (1 : ℂ) else 0)) *
          registerEPR I (i, j))).re =
        if i = j then
          (Fintype.card I : ℝ)⁻¹ * (if f i = x ∧ g i = y then 1 else 0) else 0 := by
    by_cases hij : i = j
    · subst j
      by_cases hf : f i = x <;> by_cases hg : g i = y
      · simp only [registerEPR, hf, hg, and_self, if_true, one_mul]
        rw [Complex.star_def, Complex.conj_ofReal,
          ← Complex.ofReal_mul, Complex.ofReal_re, ← sq, hs, mul_one]
      all_goals simp [registerEPR, hf, hg]
    · simp [registerEPR, hij]
  simp only [Pi.star_apply, Fintype.sum_prod_type, ht,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [SampledGame.dist, Prod.mk.injEq, Finset.mul_sum]

/-- The computational readout is the usual coarse-grained Pauli-Z measurement. -/
theorem readout_eq_synOf {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype ι] [DecidableEq ι]
    (f : (ι → F) → X) (x : X) : readout f x = Weyl.synOf Weyl.wZ f x := by
  ext i j
  rw [Weyl.synOf, Matrix.sum_apply]
  simp only [Weyl.proj_wZ, Weyl.zProj_apply]
  by_cases hij : i = j
  · subst j
    by_cases hf : f i = x
    · rw [Finset.sum_eq_single_of_mem i (by simp [hf])]
      · simp [readout, hf]
      · intro z _ hzi
        simp [Ne.symm hzi]
    · have hz : ∀ z ∈ univ.filter (fun z => f z = x),
          (if i = i then if i = z then (1 : ℂ) else 0 else 0) = 0 := by
        intro z hz
        have hzi : i ≠ z := by
          intro h
          subst z
          exact hf (Finset.mem_filter.mp hz).2
        simp [hzi]
      rw [Finset.sum_eq_zero hz]
      simp [readout, hf]
  · simp [readout, hij]

/-- In a CL sampler the EPR readout law is the sampler's actual question law. -/
theorem sampled_dist_eq_clDist {F ι : Type*} [Fintype F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι]
    (L R : (ι → F) → (ι → F)) (x y : ι → F) :
    SampledGame.dist L R x y = CL.clDist L R x y := by
  rw [SampledGame.dist_eq_card]
  unfold CL.clDist
  congr 2
  apply congrArg Finset.card
  ext s
  simp

end MIPRE.Introspection

end

end


