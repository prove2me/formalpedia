-- Prove2me | Definitions.hex_dc.hex_6a.Def_MTightCornerRoleTiltBridgeM
-- name    : MTightCornerRoleTiltBridgeM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:00:28.334591+00:00
-- url     : https://prove2.me/theorems/dc6a48b3-f238-594f-a4ed-1cb4752469fa
-- title:
--   Matroid prophet module Submission.TightCorner.RoleTiltBridgeM
-- statement:
--   Module `Submission.TightCorner.RoleTiltBridgeM` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/RoleTiltBridgeM.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_57.hex_31.Def_MTightCornerRoleTiltBridge
import Definitions.hex_15.hex_ae.Def_MTightCornerRoleTilt
import Definitions.hex_9b.hex_c0.Def_MTightCornerChenResidualExcessM

namespace TightCorner

open Finset MeasureTheory

/-! `mGen` is now imported from `ChenResidualExcessM` (the single definition `51 / 8`
in `TightCorner`); this file previously defined its own copy, removed to avoid a
name collision when both files are imported together. -/

/-- Number of generator labels of a six-role assignment: classes 1, 2, 3, 4. -/
def recordSixRoleGenCount {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Fin 6) : ℕ :=
  (recordSixRoleAssignmentClass f 1).card +
    (recordSixRoleAssignmentClass f 2).card +
    (recordSixRoleAssignmentClass f 3).card +
    (recordSixRoleAssignmentClass f 4).card

/-- `recordSixRoleGenCount` is definitionally ChenResidualExcessM's `genCount`:
both are the sum of the four generator class cardinalities in the same order. -/
theorem recordSixRoleGenCount_eq_genCount {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Fin 6) : recordSixRoleGenCount f = genCount f := rfl

/-- The `μ`-excess of a candidate pair, as in
`recordSixRole_classes_probability_tilt_product_excess_bound`. Generic in the ground
type `ι` so it applies both to `Fin n` candidates and to the abstract families of
`RoleTilt`. -/
noncomputable def recordSixRoleExcMu {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Fin 6) (R : Finset ι) : ℝ :=
  (R.card : ℝ) - ((mu : ℝ) - 1 / 4) * (recordSixRoleAssignmentClass f 1).card -
    (mu : ℝ) * (recordSixRoleAssignmentClass f 2).card -
    (mu : ℝ) * (recordSixRoleAssignmentClass f 3).card -
    (mu : ℝ) * (recordSixRoleAssignmentClass f 4).card -
    (nu : ℝ) * (recordSixRoleAssignmentClass f 5).card

/-- The reduced-charge (`m`-level) excess: charges `m-1/4, m, m, m, ν` in place of
`μ-1/4, μ, μ, μ, ν`. -/
noncomputable def recordSixRoleExcM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Fin 6) (R : Finset ι) : ℝ :=
  (R.card : ℝ) - ((mGen : ℝ) - 1 / 4) * (recordSixRoleAssignmentClass f 1).card -
    (mGen : ℝ) * (recordSixRoleAssignmentClass f 2).card -
    (mGen : ℝ) * (recordSixRoleAssignmentClass f 3).card -
    (mGen : ℝ) * (recordSixRoleAssignmentClass f 4).card -
    (nu : ℝ) * (recordSixRoleAssignmentClass f 5).card

/-- Since `mGen = μ - 4`, the `m`-excess exceeds the `μ`-excess by exactly four per
generator label. -/
theorem recordSixRoleExcM_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Fin 6) (R : Finset ι) :
    recordSixRoleExcM f R =
      recordSixRoleExcMu f R + 4 * (recordSixRoleGenCount f : ℝ) := by
  unfold recordSixRoleExcM recordSixRoleExcMu recordSixRoleGenCount mGen mu
  push_cast
  ring

/-- The scalar tilt estimate at an arbitrary real excess threshold (no sign hypothesis on
the threshold): the residual slack factor is at most `p^y` whenever `y` is below the slack.
This is `recordSixRole_probability_tilt_excess_bound` with its `0 ≤ x` hypothesis dropped;
the proof is identical because `Real.rpow_le_rpow_of_exponent_ge` needs no sign on the
threshold. The existing lemma cannot be applied at the shifted threshold `x - 5j`, which
may be negative, hence this reproved variant. -/
theorem recordSixRole_tilt_excess_bound_any
    (alpha mu' nu cutoff y : ℝ) (g₀ g₂ g₃ g₄ z r o₂ o₄ : ℕ)
    (hExcess : y ≤ (r : ℝ) - alpha * g₀ - mu' * g₂ - mu' * g₃ - mu' * g₄ - nu * z)
    (hCutoff : cutoff ≤ ((g₂ + g₃ + g₄ + z : ℕ) : ℝ)) :
    (rho : ℝ) ^ ((g₀ + g₂ + g₃ + g₄ : ℕ) : ℝ) * (1 - (p : ℝ)) ^ (z : ℝ) * (p : ℝ) ^ (r : ℝ) /
        (p : ℝ) ^ ((o₂ + o₄ : ℕ) : ℝ) ≤
      (p : ℝ) ^ y * (v : ℝ) ^ cutoff *
        (((rho : ℝ) * (p : ℝ) ^ alpha) ^ (g₀ : ℝ) *
          (((rho : ℝ) * (p : ℝ) ^ mu' / (v : ℝ)) ^ (g₂ : ℝ) / (p : ℝ) ^ (o₂ : ℝ)) *
          ((rho : ℝ) * (p : ℝ) ^ mu' / (v : ℝ)) ^ (g₃ : ℝ) *
          (((rho : ℝ) * (p : ℝ) ^ mu' / (v : ℝ)) ^ (g₄ : ℝ) / (p : ℝ) ^ (o₄ : ℝ)) *
          ((1 - (p : ℝ)) * (p : ℝ) ^ nu / (v : ℝ)) ^ (z : ℝ)) := by
  have hrho : 0 < (rho : ℝ) := by exact_mod_cast (show (0 : ℚ) < rho by decide +kernel)
  have hp : 0 < (p : ℝ) := by exact_mod_cast (show (0 : ℚ) < p by decide +kernel)
  have hp1 : (p : ℝ) < 1 := by exact_mod_cast (show p < 1 by decide +kernel)
  have hv : 0 < (v : ℝ) := by exact_mod_cast (show (0 : ℚ) < v by decide +kernel)
  have hv1 : (v : ℝ) ≤ 1 := by exact_mod_cast (show v ≤ 1 by decide +kernel)
  have hid := recordSixRole_probability_tilt_factorization
    (rho : ℝ) (p : ℝ) (v : ℝ) alpha mu' nu g₀ g₂ g₃ g₄ z r o₂ o₄ hrho hp hp1 hv
  let T :=
    ((rho : ℝ) * (p : ℝ) ^ alpha) ^ (g₀ : ℝ) *
      (((rho : ℝ) * (p : ℝ) ^ mu' / (v : ℝ)) ^ (g₂ : ℝ) / (p : ℝ) ^ (o₂ : ℝ)) *
      ((rho : ℝ) * (p : ℝ) ^ mu' / (v : ℝ)) ^ (g₃ : ℝ) *
      (((rho : ℝ) * (p : ℝ) ^ mu' / (v : ℝ)) ^ (g₄ : ℝ) / (p : ℝ) ^ (o₄ : ℝ)) *
      ((1 - (p : ℝ)) * (p : ℝ) ^ nu / (v : ℝ)) ^ (z : ℝ)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  rw [hid]
  have hpExcess : (p : ℝ) ^ ((r : ℝ) - alpha * g₀ - mu' * g₂ - mu' * g₃ - mu' * g₄ - nu * z) ≤
      (p : ℝ) ^ y :=
    Real.rpow_le_rpow_of_exponent_ge hp hp1.le hExcess
  have hvDim : (v : ℝ) ^ ((g₂ + g₃ + g₄ + z : ℕ) : ℝ) ≤ (v : ℝ) ^ cutoff :=
    Real.rpow_le_rpow_of_exponent_ge hv hv1 hCutoff
  have hdim0 : 0 ≤ (v : ℝ) ^ ((g₂ + g₃ + g₄ + z : ℕ) : ℝ) := Real.rpow_nonneg hv.le _
  have hpx0 : 0 ≤ (p : ℝ) ^ y := Real.rpow_nonneg hp.le _
  calc
    _ = ((v : ℝ) ^ ((g₂ + g₃ + g₄ + z : ℕ) : ℝ) * T) *
        (p : ℝ) ^ ((r : ℝ) - alpha * g₀ - mu' * g₂ - mu' * g₃ - mu' * g₄ - nu * z) := by
      dsimp [T]
      ring
    _ ≤ ((v : ℝ) ^ ((g₂ + g₃ + g₄ + z : ℕ) : ℝ) * T) * (p : ℝ) ^ y :=
      mul_le_mul_of_nonneg_left hpExcess (mul_nonneg hdim0 hT)
    _ ≤ ((v : ℝ) ^ cutoff * T) * (p : ℝ) ^ y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hvDim hT) hpx0
    _ = (p : ℝ) ^ y * (v : ℝ) ^ cutoff * T := by ring

/-- Class-indexed tilt estimate at an arbitrary real threshold `y` (no sign hypothesis),
with the tilt written as the per-element choice-weight product. Mirrors
`recordSixRole_classes_probability_tilt_product_excess_bound`, but allows `y < 0`, which
is what the shifted threshold `x - 5j` requires. -/
theorem recordSixRole_classes_tilt_product_bound_any
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y R : Finset ι) (f : ι → Fin 6) (cutoff y : ℝ)
    (h5 : recordSixRoleAssignmentClass f 5 ⊆ Y)
    (hExcess : y ≤ (R.card : ℝ) - ((mu : ℝ) - 1 / 4) *
      (recordSixRoleAssignmentClass f 1).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 2).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 3).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 4).card -
      (nu : ℝ) * (recordSixRoleAssignmentClass f 5).card)
    (hCutoff : cutoff ≤ (recordSixRoleResidualDimension f : ℝ)) :
    (rho : ℝ) ^ (((recordSixRoleAssignmentClass f 1 ∪
        recordSixRoleAssignmentClass f 2 ∪ recordSixRoleAssignmentClass f 3 ∪
        recordSixRoleAssignmentClass f 4).card : ℕ) : ℝ) *
      (1 - (p : ℝ)) ^ (recordSixRoleAssignmentClass f 5).card *
      (p : ℝ) ^ R.card /
        (p : ℝ) ^ ((recordSixRoleAssignmentClass f 2 ∪
          recordSixRoleAssignmentClass f 4) ∩ Y).card ≤
      (p : ℝ) ^ y * (v : ℝ) ^ cutoff *
        (∏ e, recordSixRoleChoiceWeight Y
          ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
          ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
          ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e)) := by
  let C₂ := recordSixRoleAssignmentClass f 2
  let C₄ := recordSixRoleAssignmentClass f 4
  have hgen := recordSixRole_generator_card_sum f
  have hdim := recordSixRoleResidualDimension_card_sum f
  have hdisj : Disjoint (C₂ ∩ Y) (C₄ ∩ Y) := by
    rw [Finset.disjoint_left]
    intro e he₂ he₄
    exact (Finset.disjoint_left.mp
      (recordSixRoleAssignmentClass_disjoint f 2 4 (by decide))
      (Finset.mem_inter.mp he₂).1 (Finset.mem_inter.mp he₄).1)
  have hUnion : ((C₂ ∪ C₄) ∩ Y) = (C₂ ∩ Y) ∪ (C₄ ∩ Y) := by
    ext e
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  have hO : ((C₂ ∪ C₄) ∩ Y).card = (C₂ ∩ Y).card + (C₄ ∩ Y).card := by
    rw [hUnion, Finset.card_union_of_disjoint hdisj]
  have hExcess' : y ≤ (R.card : ℝ) - ((mu : ℝ) - 1 / 4) *
      (recordSixRoleAssignmentClass f 1).card - (mu : ℝ) * C₂.card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 3).card -
      (mu : ℝ) * C₄.card - (nu : ℝ) * (recordSixRoleAssignmentClass f 5).card := by
    simpa [C₂, C₄] using hExcess
  have hCutoff' : cutoff ≤
      ((C₂.card + (recordSixRoleAssignmentClass f 3).card + C₄.card +
        (recordSixRoleAssignmentClass f 5).card : ℕ) : ℝ) := by
    simpa [hdim, C₂, C₄] using hCutoff
  have h := recordSixRole_tilt_excess_bound_any
    ((mu : ℝ) - 1 / 4) (mu : ℝ) (nu : ℝ) cutoff y
    (recordSixRoleAssignmentClass f 1).card C₂.card
    (recordSixRoleAssignmentClass f 3).card C₄.card
    (recordSixRoleAssignmentClass f 5).card R.card (C₂ ∩ Y).card (C₄ ∩ Y).card
    hExcess' hCutoff'
  have hprod := recordSixRoleChoiceWeight_product_overlap_card_formula
    Y ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
      ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
      ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) f
      (by exact_mod_cast (show (p : ℚ) ≠ 0 by decide +kernel)) h5
  rw [hgen, hO]
  dsimp [C₂, C₄] at h ⊢
  calc
    _ ≤ (p : ℝ) ^ y * (v : ℝ) ^ cutoff *
        (((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4)) ^
            (recordSixRoleAssignmentClass f 1).card *
          (((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) ^
              (recordSixRoleAssignmentClass f 2).card /
            (p : ℝ) ^ (recordSixRoleAssignmentClass f 2 ∩ Y).card) *
          ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) ^
            (recordSixRoleAssignmentClass f 3).card *
          (((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) ^
              (recordSixRoleAssignmentClass f 4).card /
            (p : ℝ) ^ (recordSixRoleAssignmentClass f 4 ∩ Y).card) *
          ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) ^
            (recordSixRoleAssignmentClass f 5).card) := by
      simpa only [Real.rpow_natCast] using h
    _ = _ := congrArg (fun z : ℝ => (p : ℝ) ^ y * (v : ℝ) ^ cutoff * z) hprod.symm

/-- `κ · p^4 > 1` at the certified parameters, in rational form. -/
theorem kappa_mul_p_pow_four_gt_one : (1 : ℚ) < kappa * p ^ 4 := by
  rw [p_eq]
  norm_num [kappa]

/-- The comparison factor `κ^{-j} · p^{x-4j} ≤ p^x`: since `κ p^4 > 1`, the factor
`(κ p^4)^{-j} ≤ 1`. -/
theorem kappa_inv_mul_rpow_le {x : ℝ} {j : ℕ} :
    ((kappa : ℝ) ^ j)⁻¹ * ((p : ℝ) ^ (x - 4 * (j : ℝ))) ≤ (p : ℝ) ^ x := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show (0 : ℚ) < p by decide +kernel)
  have hk : (1 : ℝ) < (kappa : ℝ) * (p : ℝ) ^ 4 := by
    have h := kappa_mul_p_pow_four_gt_one
    have h' : ((1 : ℚ) : ℝ) < (((kappa * p ^ 4 : ℚ) : ℝ)) := by exact_mod_cast h
    have hcast : ((kappa * p ^ 4 : ℚ) : ℝ) = (kappa : ℝ) * (p : ℝ) ^ 4 := by
      push_cast
      ring
    rw [hcast] at h'
    simpa using h'
  have hsplit : (p : ℝ) ^ (x - 4 * (j : ℝ)) = (p : ℝ) ^ x / ((p : ℝ) ^ 4) ^ j := by
    rw [Real.rpow_sub hp]
    congr 1
    rw [← pow_mul, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  rw [hsplit]
  have hone : (1 : ℝ) ≤ ((kappa : ℝ) * (p : ℝ) ^ 4) ^ j :=
    one_le_pow₀ hk.le
  rw [div_eq_mul_inv]
  have heq : (((p : ℝ) ^ 4) ^ j)⁻¹ * (((kappa : ℝ) ^ j))⁻¹ =
      (((kappa : ℝ) * (p : ℝ) ^ 4) ^ j)⁻¹ := by
    rw [mul_pow, mul_inv_rev, mul_comm]
  calc
    (((kappa : ℝ) ^ j)⁻¹ * ((p : ℝ) ^ x * (((p : ℝ) ^ 4) ^ j)⁻¹))
        = (p : ℝ) ^ x * (((kappa : ℝ) * (p : ℝ) ^ 4) ^ j)⁻¹ := by
        rw [← heq]; ring
    _ ≤ (p : ℝ) ^ x * 1 :=
        mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hone) (Real.rpow_nonneg hp.le x)
    _ = (p : ℝ) ^ x := mul_one _

/-- Per-candidate weighted tilt comparison: under the `m`-excess filter `x < excM f R`,
the `κ^{-j}`-weighted probability term is at most `p^x` times the (unchanged, `μ`-weighted)
tilt product for the candidate. -/
theorem recordSixRole_weighted_tilt_comparison
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y R : Finset ι) (f : ι → Fin 6) (cutoff x : ℝ)
    (h5 : recordSixRoleAssignmentClass f 5 ⊆ Y)
    (hExcessM : x ≤ (R.card : ℝ) - ((mGen : ℝ) - 1 / 4) *
        (recordSixRoleAssignmentClass f 1).card -
        (mGen : ℝ) * (recordSixRoleAssignmentClass f 2).card -
        (mGen : ℝ) * (recordSixRoleAssignmentClass f 3).card -
        (mGen : ℝ) * (recordSixRoleAssignmentClass f 4).card -
        (nu : ℝ) * (recordSixRoleAssignmentClass f 5).card)
    (hCutoff : cutoff ≤ (recordSixRoleResidualDimension f : ℝ)) :
    ((kappa : ℝ) ^ recordSixRoleGenCount f)⁻¹ *
        ((rho : ℝ) ^ (((recordSixRoleAssignmentClass f 1 ∪
            recordSixRoleAssignmentClass f 2 ∪ recordSixRoleAssignmentClass f 3 ∪
            recordSixRoleAssignmentClass f 4).card : ℕ) : ℝ) *
          (1 - (p : ℝ)) ^ (recordSixRoleAssignmentClass f 5).card *
          (p : ℝ) ^ R.card /
            (p : ℝ) ^ ((recordSixRoleAssignmentClass f 2 ∪
              recordSixRoleAssignmentClass f 4) ∩ Y).card) ≤
      (p : ℝ) ^ x * ((v : ℝ) ^ cutoff *
        (∏ e, recordSixRoleChoiceWeight Y
          ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
          ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
          ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e))) := by
  classical
  set j := recordSixRoleGenCount f with hj
  -- From `x < excM f R = excMu f R + 5j` we get `x - 5j ≤ excMu f R`.
  have hExcessMu : x - 4 * (j : ℝ) ≤ recordSixRoleExcMu f R := by
    have hrel := recordSixRoleExcM_eq f R
    have hM : x ≤ recordSixRoleExcM f R := by simpa [recordSixRoleExcM] using hExcessM
    rw [hrel, ← hj] at hM
    linarith
  have htilt := recordSixRole_classes_tilt_product_bound_any Y R f cutoff (x - 4 * (j : ℝ)) h5
    hExcessMu hCutoff
  have hweight := kappa_inv_mul_rpow_le (x := x) (j := j)
  calc
    ((kappa : ℝ) ^ j)⁻¹ *
        ((rho : ℝ) ^ (((recordSixRoleAssignmentClass f 1 ∪
            recordSixRoleAssignmentClass f 2 ∪ recordSixRoleAssignmentClass f 3 ∪
            recordSixRoleAssignmentClass f 4).card : ℕ) : ℝ) *
          (1 - (p : ℝ)) ^ (recordSixRoleAssignmentClass f 5).card *
          (p : ℝ) ^ R.card /
            (p : ℝ) ^ ((recordSixRoleAssignmentClass f 2 ∪
              recordSixRoleAssignmentClass f 4) ∩ Y).card)
        ≤ ((kappa : ℝ) ^ j)⁻¹ *
          ((p : ℝ) ^ (x - 4 * (j : ℝ)) * ((v : ℝ) ^ cutoff *
            (∏ e, recordSixRoleChoiceWeight Y
              ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
              ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
              ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e)))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity : (0 : ℝ) ≤ ((kappa : ℝ) ^ j)⁻¹)
      -- `htilt` has the factor grouped as `p^y * v^cutoff * ∏`; regroup by ring.
      calc
        _ ≤ _ := htilt
        _ = _ := by ring
    _ = (((kappa : ℝ) ^ j)⁻¹ * (p : ℝ) ^ (x - 4 * (j : ℝ))) *
        ((v : ℝ) ^ cutoff *
          (∏ e, recordSixRoleChoiceWeight Y
            ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
            ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
            ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e))) := by ring
    _ ≤ (p : ℝ) ^ x * ((v : ℝ) ^ cutoff *
        (∏ e, recordSixRoleChoiceWeight Y
          ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
          ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
          ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e))) := by
      have hprod0 : 0 ≤ (v : ℝ) ^ cutoff *
          (∏ e, recordSixRoleChoiceWeight Y
            ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
            ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
            ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e)) := by
        apply mul_nonneg (Real.rpow_nonneg (by exact_mod_cast (show (0 : ℚ) ≤ v by decide +kernel)) _)
        apply Finset.prod_nonneg
        intro e _
        have hr : (0 : ℝ) < (rho : ℝ) := by exact_mod_cast (show (0 : ℚ) < rho by decide +kernel)
        have hp' : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show (0 : ℚ) < p by decide +kernel)
        have hv' : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (show (0 : ℚ) < v by decide +kernel)
        have h1p : (0 : ℝ) < 1 - (p : ℝ) := by
          have : (p : ℝ) < 1 := by exact_mod_cast (show p < 1 by decide +kernel)
          linarith
        unfold recordSixRoleChoiceWeight
        split_ifs <;> positivity
      exact mul_le_mul_of_nonneg_right hweight hprod0

end TightCorner


