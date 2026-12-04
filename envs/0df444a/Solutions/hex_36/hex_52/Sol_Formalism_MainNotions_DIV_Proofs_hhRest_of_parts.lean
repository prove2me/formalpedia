-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.hhRest_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:30:50.312322+00:00
-- url     : https://prove2.me/submissions/4978dd1b-044e-4d1d-b8b5-2e88414de8e2

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Definitions.hex_69.hex_d6.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_HeightBoundOfComponentBounds
import Theorems.hex_dc.hex_e2.Thm_Formalism_MainNotions_DIV_Proofs_cOut_headD
import Theorems.hex_2f.hex_bf.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_b
import Theorems.hex_44.hex_09.Thm_Formalism_MainNotions_DIV_Proofs_bPol_le
import Theorems.hex_5e.hex_fb.Thm_Formalism_MainNotions_DIV_Proofs_const_rank_base_le_poly_fourth
import Theorems.hex_0e.hex_80.Thm_Formalism_MainNotions_DIV_Proofs_hExpl6_lower_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions
namespace Formalism.MainNotions.DIV.Proofs
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (CH : ℝ) (Eb Ec CF0 : List ℝ → ℝ)
    (hCH : max (max (Eb Fm.cOut) (Ec Fm.cOut)) (max (CF0 Fm.cOut) (EdHH Fm.cOut)) + 1 ≤ CH)
    (hb : ∃ x0 : ℝ, ∀ x ≥ x0, Fm.x1 < x → ∀ (i : Fm.Ix x) u,
      (((Fm.D x i).fm u).lat 0).muMax ≤ (Fm.L x i).sc.x ^ Eb Fm.cOut * (Fm.L x i).sc.b)
    (hc : ∃ x0 : ℝ, ∀ x ≥ x0, Fm.x1 < x → ∀ (i : Fm.Ix x) u,
      (Fm.L x i).Ga + (Fm.L x i).Fo - (Fm.L x i).Ee u ≤ (Fm.L x i).sc.x ^ Ec Fm.cOut * (Fm.L x i).sc.b)
    (hTu : TuSize Fm)
    (he : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (_ : Fm.x1 < x) (i : Fm.Ix x),
      (Fm.D x i).div.RR.muMax + meanE (Fm.D x i) (fun e => Real.log ((Fm.X x i).kapR e)) ≤
        (Fm.L x i).sc.x ^ CF0 Fm.cOut * (Fm.L x i).sc.b) :
    HHRestB Fm CH := by
  intro C
  obtain ⟨xb, hb⟩ := hb
  obtain ⟨xc, hc⟩ := hc
  obtain ⟨xd, hd⟩ := hExpl6_lower_pow Fm hTu
  obtain ⟨xe, he⟩ := he
  refine ⟨max (max xb xc) (max xd (max xe (max 9 |C|))), fun x hx hx1 i u => ?_⟩
  have gb : xb ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have gc : xc ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have gd : xd ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have ge : xe ≤ x := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  have g9 : max 9 |C| ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  have hsc : (Fm.L x i).sc.x = x := Fm.L_x x i hx1
  have hCt : (Fm.L x i).Ct = Fm.Ct := Fm.Ct_eq x i
  have hx9 : 9 ≤ x := (le_max_left _ _).trans g9
  have hx0 : 0 < x := by linarith
  have hx1' : 1 ≤ x := by linarith
  have tb := hb x gb hx1 i u
  have tc := hc x gc hx1 i u
  have td := hd x gd hx1 i u
  have te := he x ge hx1 i
  have t0 := (const_rank_base_le_poly_fourth (L := Fm.L x i) C).trans
    (bPol_le (Fm.sizes x hx1 i) |C| 4 (by rw [hsc]; exact g9))
  rw [hsc] at tb tc te t0 ⊢
  rw [hCt] at t0
  set b := (Fm.L x i).sc.b
  have hb1 : 1 ≤ b := HHParts.one_le_b (Fm.L x i)
  set E := max (max (Eb Fm.cOut) (Ec Fm.cOut)) (max (CF0 Fm.cOut) (EdHH Fm.cOut)) with hE
  have rp : ∀ a : ℝ, a ≤ E → x ^ a * b ≤ x ^ E * b := fun a h =>
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx1' h) (by linarith)
  have hEd : EdHH Fm.cOut = 9 * (max Fm.Ct 5 + 3) + 1 := by unfold EdHH; rw [cOut_headD]
  have u1 := rp _ (le_trans (le_max_left _ _) (le_max_left _ _) : Eb Fm.cOut ≤ E)
  have u2 := rp _ (le_trans (le_max_right _ _) (le_max_left _ _) : Ec Fm.cOut ≤ E)
  have u3 := rp _ (le_trans (le_max_left _ _) (le_max_right _ _) : CF0 Fm.cOut ≤ E)
  have hdE : 9 * (max Fm.Ct 5 + 3) + 1 ≤ E := hEd ▸ le_trans (le_max_right _ _) (le_max_right _ _)
  have u4 := rp _ hdE
  have h5 : (0:ℝ) ≤ max Fm.Ct 5 + 3 := by have := le_max_right Fm.Ct 5; linarith
  have u5 := rp (((4 : ℕ) : ℝ) * (max Fm.Ct 5 + 3) + 1) (by push_cast; linarith)
  have hxE : x ^ (E + 1) * b = x * (x ^ E * b) := by rw [Real.rpow_add hx0, Real.rpow_one]; ring
  have hCHb : x ^ (E + 1) * b ≤ x ^ CH * b :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx1' hCH) (by linarith)
  have hpos : 0 ≤ x ^ E * b := by positivity
  have h5x : 5 * (x ^ E * b) ≤ x * (x ^ E * b) := mul_le_mul_of_nonneg_right (by linarith) hpos
  linarith
end Formalism.MainNotions.DIV.Proofs
