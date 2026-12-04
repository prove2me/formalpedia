-- Prove2me | solution 1 for GlobalTheory.TranslateShift.genVal_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:00:09.991969+00:00
-- url     : https://prove2.me/submissions/e7ebed46-222d-4226-9f83-f1cabb0dc20e

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToFSurjectiveFractionRing
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_2c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecValTranslate
import Theorems.hex_b6.hex_4d.Thm_GlobalTheory_TranslateShift_isLift_phi
import Theorems.hex_5f.hex_e7.Thm_GlobalTheory_AppellHumbertTrivial_hermForm_add_left
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_CubeValues_ex_add_period
import Theorems.hex_1f.hex_2a.Thm_GlobalTheory_EigenNorm_hermForm_add_left
import Theorems.hex_6d.hex_c9.Thm_GlobalTheory_EigenNorm_hermForm_conj
import Theorems.hex_e9.hex_96.Thm_GlobalTheory_FrameValue_ahFactor_ne_zero
import Theorems.hex_6b.hex_72.Thm_GlobalTheory_FrameValue_ahFactor_zero
import Theorems.hex_47.hex_58.Thm_GlobalTheory_FrameValue_const_of_norm_periodic
import Theorems.hex_83.hex_1d.Thm_GlobalTheory_FrameValue_differentiable_genVal
import Theorems.hex_3a.hex_f4.Thm_GlobalTheory_FrameValue_genVal_add_period
import Theorems.hex_0b.hex_a0.Thm_GlobalTheory_FrameValue_hermForm_zero_left
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.TranslateShift
open CubeValues SymmetricSemicharacter EigenNorm FrameValue TwistedTheta ConstFam Out DVR
variable [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
variable (D : DegPre ℂ)
variable {D} {g : ℕ} {u : HolUnif D.P.A D.P.L g}
variable {Hm : Matrix (Fin g) (Fin g) ℂ} {χ : u.Λ → ℂ}
namespace GlobalTheory.TranslateShift
theorem _root_.solution (h : u.IsAH Hm χ) {b : TF (R := ℂ) ℂ ⟶ D.P.A} {bt : Fin g → ℂ}
    (hb : (show Sp ℂ ⟶ _ from b.left) = (u.ex bt).left)
    {α y : D.X} {c c' : Fin g → ℂ} (hc : u.ex c = D.c α) (hc' : u.ex c' = D.c (α + y)) {k : ℕ} {l : Fin g → ℂ}
    (hl : k • bt + c = c' + l) (w : LB.Gen (LB.LinComb D.P.L (DegPre.phiφ D ℂ y α b) (DegPre.deltaε k)))
    (hw : w.IsGen) (z : Fin g → ℂ) :
    genVal u D.P.isLB w ((u.ex z).left ≫ (sect D).left) (phiLift c c' bt z) =
      Complex.exp (-(Real.pi * hermForm Hm z l)) *
        genVal u D.P.isLB w ((u.ex 0).left ≫ (sect D).left) (phiLift c c' bt 0) := by
  obtain ⟨U, hU⟩ : ∃ U : (Fin g → ℂ) → ℂ,
    ∀ z, U z = genVal u D.P.isLB w ((u.ex z).left ≫ (sect D).left) (phiLift c c' bt z) := ⟨_, fun _ => rfl⟩
  have hd : Differentiable ℂ U := by
    have := differentiable_genVal D.P.isLB hw (sect D).left (q := id) differentiable_id
      (z := fun z => phiLift c c' bt z)
      (by rintro (i | i) <;> fin_cases i <;> simp [phiLift] <;> fun_prop) (fun z => isLift_phi hb hc hc' z)
    simpa only [id, ← hU] using this
  have hper : ∀ (m : u.Λ) z, U (z + m) = Complex.exp (-(Real.pi * hermForm Hm l m)) * U z := fun m z => by
    have e : phiLift c c' bt (z + m) = fun i => phiLift c c' bt z i +
        ((Sum.elim ![m, m, 0, 0] ![m, m, 0, 0] : Fin 4 ⊕ Fin 4 → u.Λ) i : Fin g → ℂ) := by
      funext i
      rcases i with i | i <;> fin_cases i <;> simp [phiLift] <;> abel
    rw [hU, hU, ex_add_period u z m m.2, e, genVal_add_period D.P.isLB h w (isLift_phi hb hc hc' z)]
    congr 1
    have n := ahFactor_ne_zero h m z
    have n' := Complex.exp_ne_zero (Real.pi * hermForm Hm bt m)
    have e' := congrArg (fun x => Complex.exp (Real.pi * hermForm Hm x m)) hl
    simp only [hermForm_add_left, mul_add, Complex.exp_add, exp_nsmul] at e'
    simp only [Fintype.prod_sum_type, Fin.prod_univ_four, DegPre.deltaε, DegPre.famε, phiLift, Sum.elim_inl,
      Sum.elim_inr, Matrix.cons_val, ahFactor_zero D.P.isLB h, ahFactor_translate, zpow_neg, mul_zpow,
      zpow_one, one_zpow, _root_.mul_one, zpow_sub₀ n, zpow_sub₀ n', zpow_natCast, Complex.exp_neg]
    field_simp
    linear_combination -e'
  have dH : Differentiable ℂ fun z => hermForm Hm z l := by
    simp only [hermForm, dotProduct]
    fun_prop
  have hc := const_of_norm_periodic u (F := fun z => U z * Complex.exp (Real.pi * hermForm Hm z l))
    (hd.mul (dH.const_mul _).cexp) (fun m z => by
      simp only [hper, hermForm_add_left, norm_mul, Complex.norm_exp]
      rw [mul_comm (Real.exp _), _root_.mul_assoc, ← Real.exp_add, hermForm_conj Hm h.1 l m]
      congr 2
      simp
      ring) z 0
  simp only [hermForm_zero_left, mul_zero, Complex.exp_zero, _root_.mul_one] at hc
  rw [← hU, ← hU, ← hc, Complex.exp_neg]
  field_simp
end GlobalTheory.TranslateShift
