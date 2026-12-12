-- Prove2me | Definitions.hex_ae.hex_ff.Def_MTightCornerShadeRole
-- name    : MTightCornerShadeRole
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:49:40.235468+00:00
-- url     : https://prove2.me/theorems/aefffb74-2a46-5089-a311-ceeb1142ba17
-- title:
--   Matroid prophet module Submission.TightCorner.ShadeRole
-- statement:
--   Module `Submission.TightCorner.ShadeRole` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ShadeRole.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_98.hex_6e.Def_MTightCornerShade

namespace TightCorner.Shade
open Finset OAI.MatroidProphet
noncomputable section
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

private theorem avg_dc (f : Prop → Prop → ℝ) :
    uniformAverage (fun a : ChenDCSeed => f (recordBitCode a.1 < 131) (recordBitCode a.2 < 31840)) =
    (rho : ℝ) * ((t : ℝ) * f True True + (1-t) * f True False) +
    (1-rho) * ((t : ℝ) * f False True + (1-t) * f False False) := by
  have h (P : Prop) : uniformAverage (fun b : Fin 18 → Bool => f P (recordBitCode b < 31840)) =
      (t : ℝ) * f P True + (1-t) * f P False := by
    have he (b : Fin 18 → Bool) : f P (recordBitCode b < 31840) =
        if recordBitCode b < 31840 then f P True else f P False := by by_cases ha : recordBitCode b < 31840 <;> simp [ha]
    simp_rw [he]
    rw [avg_if,threshold_frequency 18 31840 (by norm_num)]
    norm_num [t]
  rw [uniformAverage_prod_left']
  simp_rw [h]
  exact avg_bits (fun P => (t : ℝ) * f P True + (1-t) * f P False)

private def hit (J Z R : Finset (Fin k)) (i : Fin k) (x : ChenDCSeed) : Prop :=
  recordRoleConstraint J Z R i (recordLocalDCBlockEquiv.symm (x,(false,fun _ => false,fun _ => false)))

private def factor (J Z R Y : Finset (Fin k)) (i : Fin k) (x : ChenDCSeed) : ℝ :=
  if hit J Z R i x then (if i ∈ Y then localWt x.1 else 1) else 0

private theorem local_rate (J Z R Y : Finset (Fin k)) (i : Fin k)
    (hJZ : Disjoint J Z) (hZR : Disjoint Z R) (hZY : Z ⊆ Y) (hRY : R ⊆ Y) :
    uniformAverage (factor J Z R Y i) ≤
      (if i ∈ J then (rho : ℝ) else 1) * (if i ∈ Z then 1-(p : ℝ) else 1) *
        (if i ∈ R \ J then (p : ℝ) else 1) := by
  let f := fun (D C : Prop) =>
    if (if i ∈ J then D else if i ∈ Z then ¬ D ∧ ¬ C else if i ∈ R ∧ i ∉ J then D ∨ C else True)
    then (if i ∈ Y then (if D then (shade : ℝ)/rho else (1-(shade : ℝ))/(1-rho)) else 1) else 0
  have he : factor J Z R Y i = fun x : ChenDCSeed => f (recordBitCode x.1 < 131) (recordBitCode x.2 < 31840) := by
    funext x
    have hd : roleD (recordLocalDCBlockEquiv.symm (x,(false,fun _ => false,fun _ => false))) ↔ recordBitCode x.1 < 131 := Iff.rfl
    have hc : roleC (recordLocalDCBlockEquiv.symm (x,(false,fun _ => false,fun _ => false))) ↔ recordBitCode x.2 < 31840 := Iff.rfl
    simp only [factor,hit,recordRoleConstraint,hd,hc,mem_filter,localWt,f]
    split_ifs <;> rfl
  rw [he,avg_dc]
  by_cases hj : i ∈ J
  · have hz := disjoint_left.mp hJZ hj
    by_cases hy : i ∈ Y <;> norm_num [f,hj,hz,hy,rho,shade,t]
  by_cases hz : i ∈ Z
  · have hr := disjoint_left.mp hZR hz
    norm_num [f,hj,hz,hZY hz,hr,t,rho,p,shade]
  by_cases hr : i ∈ R
  · norm_num [f,hj,hz,hr,hRY hr,rho,p,shade,t]
  by_cases hy : i ∈ Y <;> norm_num [f,hj,hz,hr,hy,rho,shade,t]

private theorem prob (J Z R Y K : Finset (Fin k))
    (hJZ : Disjoint J Z) (hZR : Disjoint Z R) (hZY : Z ⊆ Y) (hRY : R ⊆ Y) (hJR : J ∩ R ⊆ K ∩ Y) :
    uniformAverage (fun b : Fin k → ChenDCSeed => if ∀ i, hit J Z R i (b i) then wt Y b else 0) ≤
      (rho : ℝ)^J.card * (1-(p : ℝ))^Z.card * (p : ℝ)^R.card / (p : ℝ)^(K ∩ Y).card := by
  have he (b : Fin k → ChenDCSeed) : (if ∀ i, hit J Z R i (b i) then wt Y b else 0) =
      ∏ i, factor J Z R Y i (b i) := by
    split
    next h => simp only [factor,h,ite_true,prod_ite_mem_eq,wt]
    next h =>
      obtain ⟨i,hi⟩ := not_forall.mp h
      exact (prod_eq_zero (mem_univ i) (by simp [factor,hi])).symm
  simp_rw [he]
  rw [avg_prod]
  have hn (i : Fin k) : 0 ≤ uniformAverage (factor J Z R Y i) := by
    unfold uniformAverage
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg; intro a _
    have := local_pos a.1
    unfold factor; split_ifs <;> positivity
  refine (Finset.prod_le_prod (s := univ) (fun i _ => hn i) (fun i _ => local_rate J Z R Y i hJZ hZR hZY hRY)).trans ?_
  rw [prod_mul_distrib,prod_mul_distrib]
  simp only [prod_ite_mem_eq,prod_const]
  have hp : 0 < (p : ℝ) := by norm_num [p]
  have hp' : (p : ℝ) ≤ 1 := by norm_num [p]
  have hr : 0 < (rho : ℝ) := by norm_num [rho]
  have hq := sub_nonneg.mpr hp'
  have hl : (R \ J).card + (K ∩ Y).card ≥ R.card := by
    have hh := card_sdiff_add_card_inter R J
    rw [inter_comm] at hh
    have := card_le_card hJR; omega
  rw [le_div_iff₀ (by positivity),mul_assoc _ ((p : ℝ)^_),← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hp' hl) (by positivity)

theorem weighted_role (Y R : Finset (Fin k)) (r : Fin k → Fin 6)
    (hd : Disjoint (recordSixRoleAssignmentClass r 1 ∪ recordSixRoleAssignmentClass r 3 ∪
       recordSixRoleAssignmentClass r 5) R)
    (hr : R ⊆ Y) (hz : recordSixRoleAssignmentClass r 5 ⊆ Y) :
    uniformAverage (fun b => if chenFocalRoleEvent b r R then wt Y b else 0) ≤
      (rho : ℝ)^(chenRoleGenerators r).card * (1-(p : ℝ))^(recordSixRoleAssignmentClass r 5).card *
        (p : ℝ)^R.card / (p : ℝ)^((recordSixRoleAssignmentClass r 2 ∪ recordSixRoleAssignmentClass r 4) ∩ Y).card := by
  have hd1 := Finset.disjoint_of_subset_left (Finset.subset_union_left.trans Finset.subset_union_left) hd
  have hd3 := Finset.disjoint_of_subset_left (Finset.subset_union_right.trans Finset.subset_union_left) hd
  have hd5 := Finset.disjoint_of_subset_left Finset.subset_union_right hd
  refine le_trans (le_of_eq ?_) (prob (chenRoleGenerators r) (recordSixRoleAssignmentClass r 5) R Y
    (recordSixRoleAssignmentClass r 2 ∪ recordSixRoleAssignmentClass r 4)
    (recordSixRole_generator_witness_disjoint r) hd5 hz hr (recordSixRole_overlap_subset r R Y hd1 hd3 hr))
  apply congrArg uniformAverage; funext b
  unfold chenFocalRoleEvent hit; split_ifs <;> rfl

end
end TightCorner.Shade


