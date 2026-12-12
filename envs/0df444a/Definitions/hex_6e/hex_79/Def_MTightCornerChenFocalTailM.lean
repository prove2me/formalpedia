-- Prove2me | Definitions.hex_6e.hex_79.Def_MTightCornerChenFocalTailM
-- name    : MTightCornerChenFocalTailM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:02:26.722282+00:00
-- url     : https://prove2.me/theorems/6e79d41b-8e07-5d6e-ab94-7974410efceb
-- title:
--   Matroid prophet module Submission.TightCorner.ChenFocalTailM
-- statement:
--   Module `Submission.TightCorner.ChenFocalTailM` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenFocalTailM.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_ae.hex_ff.Def_MTightCornerShadeRole
import Definitions.hex_dc.hex_6a.Def_MTightCornerRoleTiltBridgeM

namespace TightCorner
open Finset Shade OAI.MatroidProphet
noncomputable section
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

private theorem flat_mem (Q : (Fin k → Fin 6) → Finset (Finset (Fin k)))
    (r : Fin k → Fin 6) (R : Finset (Fin k)) :
    (r, R) ∈ recordSixRoleFlatten Q ↔ R ∈ Q r := by
  constructor
  · intro h
    rcases Finset.mem_biUnion.mp h with ⟨r', _, h⟩
    rcases Finset.mem_image.mp h with ⟨R', hR', h⟩
    cases h
    exact hR'
  · intro h
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_image.mpr ⟨R, h, rfl⟩⟩

private abbrev Pair (n : ℕ) := (Fin n → Fin 6) × Finset (Fin n)
private def price (q : Pair k) : ℝ :=
  ((kappa : ℝ)^genCount q.1)⁻¹ / (p : ℝ)^chenRoleExcessM q.1 q.2

private theorem price_pos (q : Pair k) : 0 < price q := by
  have hp : 0 < (p : ℝ) := by norm_num [p]
  have hk : 0 < (kappa : ℝ) := by norm_num [kappa]
  unfold price; positivity

/-- Count all the live pairs above the attained multiplicity threshold,
rather than first choosing a tail level. -/
private theorem moment_point (Q : (Fin k → Fin 6) → Finset (Finset (Fin k)))
    (event : (Fin k → Fin 6) → Finset (Fin k) → Prop) :
    Real.exp ((d : ℝ) * chenMultiplicityExcess Q event) ≤
      1 + ∑ q ∈ recordSixRoleFlatten Q, if event q.1 q.2 then price q else 0 := by
  let z := chenMultiplicityExcess Q event
  have hz : 0 ≤ z := chenMultiplicityExcess_nonneg _ _
  have hn (q : Pair k) : 0 ≤ if event q.1 q.2 then price q else 0 := by
    split; exact (price_pos _).le; exact le_rfl
  by_cases hz0 : z = 0
  · unfold z at hz0; rw [hz0,mul_zero,Real.exp_zero]
    exact le_add_of_nonneg_right (sum_nonneg fun q _ => hn q)
  have hv : z ∈ chenMultiplicityExcessValues Q event := by
    have hne : (chenMultiplicityExcessValues Q event).Nonempty := ⟨0,by simp [chenMultiplicityExcessValues]⟩
    obtain ⟨s,hs,he⟩ := exists_mem_eq_sup' hne id
    change (chenMultiplicityExcessValues Q event).sup' hne id ∈ _
    rw [he]; exact hs
  obtain ⟨j,hj⟩ := multi_excess_value_admissible hv hz0
  let T := (chenLivePairs Q event).filter fun q => genCount q.1 = j ∧ z ≤ chenRoleExcessM q.1 q.2
  have hc : (kappa : ℝ) ^ j ≤ T.card := by exact_mod_cast (show kappa ^ j ≤ T.card from hj)
  have hs : T ⊆ recordSixRoleFlatten Q := by
    rintro ⟨r,R⟩ h
    exact (flat_mem _ r R).mpr (mem_chenLivePairs.mp (mem_filter.mp h).1).1
  have hp : 0 < (p : ℝ) := by norm_num [p]
  have hp1 : (p : ℝ) ≤ 1 := by norm_num [p]
  have hk : 0 < (kappa : ℝ)^j := pow_pos (by norm_num [kappa]) _
  have hloc (q : Pair k) (h : q ∈ T) : Real.exp ((d : ℝ) * z) / (kappa : ℝ)^j ≤
      if event q.1 q.2 then price q else 0 := by
    obtain ⟨hl,hj',he⟩ := mem_filter.mp h
    rw [if_pos (mem_chenLivePairs.mp hl).2,price,hj']
    have hd : Real.exp ((d : ℝ) * z) ≤ ((p : ℝ)^chenRoleExcessM q.1 q.2)⁻¹ := by
      rw [Real.rpow_def_of_pos hp,← Real.exp_neg,Real.exp_le_exp]
      have hlog := decay_lt_log
      have hlt : 0 < (d : ℝ) := by norm_num [d]
      linarith only [mul_le_mul_of_nonneg_right hlog.le hz,mul_le_mul_of_nonneg_left he (hlt.trans hlog).le]
    rw [div_eq_mul_inv,div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hk.le)
  calc
    _ = ((kappa : ℝ)^j) * (Real.exp ((d : ℝ) * z) / (kappa : ℝ)^j) := (mul_div_cancel₀ _ hk.ne').symm
    _ ≤ (T.card : ℝ) * (Real.exp ((d : ℝ) * z) / (kappa : ℝ)^j) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = ∑ _q ∈ T, Real.exp ((d : ℝ) * z) / (kappa : ℝ)^j := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := ((sum_le_sum hloc).trans (sum_le_sum_of_subset_of_nonneg hs (fun q _ _ => hn q))).trans
      (le_add_of_nonneg_left zero_le_one)

private def tiltWeight (Y : Finset (Fin k)) (r : Fin k → Fin 6) : ℝ :=
  (v : ℝ) ^ (recordSixRoleResidualDimension r : ℝ) *
    (∏ e, recordSixRoleChoiceWeight Y
      ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
      ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
      ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (r e))

private theorem one_moment (Y : Finset (Fin k)) (q : Pair k)
    (hd : Disjoint (recordSixRoleAssignmentClass q.1 1 ∪ recordSixRoleAssignmentClass q.1 3 ∪
       recordSixRoleAssignmentClass q.1 5) q.2)
    (hr : q.2 ⊆ Y) (hz : recordSixRoleAssignmentClass q.1 5 ⊆ Y) :
    uniformAverage (fun b => wt Y b * (if chenFocalRoleEvent b q.1 q.2 then price q else 0)) ≤
      tiltWeight Y q.1 := by
  have he (b : Fin k → ChenDCSeed) : wt Y b * (if chenFocalRoleEvent b q.1 q.2 then price q else 0) =
      price q * (if chenFocalRoleEvent b q.1 q.2 then wt Y b else 0) := by split <;> ring
  simp_rw [he,uniformAverage_mul_left]
  refine (mul_le_mul_of_nonneg_left (weighted_role Y q.2 q.1 hd hr hz) (price_pos q).le).trans ?_
  have hp : 0 < (p : ℝ) := by norm_num [p]
  have h := recordSixRole_weighted_tilt_comparison Y q.2 q.1 (recordSixRoleResidualDimension q.1 : ℝ)
    (chenRoleExcessM q.1 q.2) hz le_rfl le_rfl
  rw [Real.rpow_natCast,recordSixRoleGenCount_eq_genCount] at h
  unfold price
  rw [div_mul_eq_mul_div,div_le_iff₀ (Real.rpow_pos_of_pos hp _),mul_comm (tiltWeight _ _)]
  exact h

/-- Exponential moment under a likelihood ratio on Y alone. -/
theorem frozen_moment (Y : Finset (Fin k))
    (Q : (Fin k → Fin 6) → Finset (Finset (Fin k)))
    (hvalid : ∀ r R, R ∈ Q r → Disjoint (recordSixRoleAssignmentClass r 1 ∪
      recordSixRoleAssignmentClass r 3 ∪ recordSixRoleAssignmentClass r 5) R ∧
      R ⊆ Y ∧ recordSixRoleAssignmentClass r 5 ⊆ Y)
    (vfun : ∀ r : Fin k → Fin 6, Fin 2 × Fin k →
      (Fin (recordSixRoleResidualDimension r) → ℝ) →ₗ[ℝ] ℝ)
    (cfun : (Fin k → Fin 6) → Fin 2 × Fin k → ℝ)
    (ha : ∀ r R, R ∈ Q r → ∃ y : Fin (recordSixRoleResidualDimension r) → ℝ,
      (∀ s i, vfun r (s, i) y + cfun r (s, i) ≠ 0) ∧
      ∀ i, i ∈ R ↔ 0 < vfun r (0, i) y + cfun r (0, i) ∧
        0 < vfun r (1, i) y + cfun r (1, i)) :
    uniformAverage (fun b => wt Y b * Real.exp ((d : ℝ) * chenMultiplicityExcess Q (chenFocalRoleEvent b))) ≤
      1 + Real.exp ((alpha : ℝ) * k + (bY : ℝ) * Y.card) := by
  refine (uniformAverage_mono (fun b => mul_le_mul_of_nonneg_left (moment_point Q (chenFocalRoleEvent b))
    (wt_pos Y b).le)).trans ?_
  simp only [mul_add,mul_one,mul_sum,uniformAverage_add,wt_average]
  rw [avg_sum (recordSixRoleFlatten Q) (fun q b => wt Y b * (if chenFocalRoleEvent b q.1 q.2 then price q else 0))]
  apply add_le_add_right
  have hsum : (∑ q ∈ recordSixRoleFlatten Q, uniformAverage (fun b => wt Y b *
      (if chenFocalRoleEvent b q.1 q.2 then price q else 0))) ≤ ∑ q ∈ recordSixRoleFlatten Q, tiltWeight Y q.1 := by
    apply sum_le_sum
    rintro ⟨r,R⟩ hq
    obtain ⟨hd,hr,hz⟩ := hvalid r R ((flat_mem Q r R).mp hq)
    exact one_moment Y (r,R) hd hr hz
  refine hsum.trans ?_
  rw [recordSixRole_sum_flatten Q (fun q => tiltWeight Y q.1)]
  have haff := certified_six_role_fin_affine_intersection_tail_bound_on
    Y vfun cfun Q (fun f R hR => (hvalid f R hR).2.1) ha
  have h0 := recordTail_prefactor_decay_bound_real_exact k Y.card 0 (by simpa using card_le_univ Y) le_rfl
  simp only [Real.rpow_zero,one_mul,mul_zero,zero_add] at h0
  refine le_trans ?_ h0
  simpa only [tiltWeight,Real.rpow_natCast,Fintype.card_fin,Finset.mul_sum] using haff

end
end TightCorner


