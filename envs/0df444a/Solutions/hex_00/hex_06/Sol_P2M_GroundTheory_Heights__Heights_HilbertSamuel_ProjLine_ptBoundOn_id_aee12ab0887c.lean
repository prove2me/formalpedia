-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_ptBoundOn_id_aee12ab0887c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:22:15.743044+00:00
-- url     : https://prove2.me/submissions/454e8d41-2f01-4b65-9c93-c3b4c246f2ed

import Mathlib
import Definitions.hex_b6.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithRes
import Definitions.hex_65.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Objects
import Definitions.hex_ca.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsExamples
import Definitions.hex_db.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_PenHost
import Definitions.hex_a3.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_TargetSt
import Definitions.hex_f9.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AmpleSt
import Definitions.hex_a3.hex_6e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ProjDefs
import Definitions.hex_29.hex_02.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqZeroOfSecTraceMulEqZero
import Definitions.hex_62.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ExistsNatMulMemConeRingIntFin
import Definitions.hex_32.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_HSClosing
import Definitions.hex_46.hex_37.Def_ReciprocityTheory_GeometryOfNumbers_AsymptoticSequences_DefectSt
import Definitions.hex_28.hex_05.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_PenHSRes
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_00.hex_b8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMDefs
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Theorems.hex_2b.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_eq_zero_of_aeval_y_f7e6b7853058
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a6.hex_41.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_mhAdd_fc467322316c
import Theorems.hex_5e.hex_43.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_mhMul_fa685b51c398
import Theorems.hex_d4.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_mhNeg_939cfeec3808
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics MeasureTheory
  Topology
noncomputable section
set_option linter.unusedSectionVars false
attribute [instance] HSMBlockDatum.meas HSMBlockDatum.borel
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjLine
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ProjLine
theorem _root_.solution (n : ℕ) (U : Set (Ix (Fin 2) → ℂ)) {c : ℝ} (hc : 1 ≤ c) (f : FnField) :
    PtBoundOn (ι := GlobalTheory (Fin 2)) y fsLine1 fsLine1 n U c f f := by
  intro dg dh dg' dh' g h g' h' hg hh hdeg he hg' hh' hdeg' he' z _ hz hz'
  have hd : dg + dh' = dg' + dh := by
    funext k
    have h1 := hdeg k
    have h2 := hdeg' k
    simp only [Pi.add_apply]
    omega
  have hf : IsMultiHomog (g * h' + -(g' * h)) (dg + dh') := by
    refine mhAdd (mhMul hg hh') (mhNeg ?_)
    rw [hd]
    exact mhMul hg' hh
  have h0 : aeval y (g * h' + -(g' * h)) = 0 := by
    rw [map_add, map_neg, map_mul, map_mul, he, he']
    ring
  have hpoly : g * h' = g' * h := by
    have := eq_zero_of_aeval_y hf h0
    linear_combination this
  have hev : eval z (MvPolynomial.map (Int.castRingHom ℂ) g) * eval z (MvPolynomial.map (Int.castRingHom ℂ) h') =
      eval z (MvPolynomial.map (Int.castRingHom ℂ) g') * eval z (MvPolynomial.map (Int.castRingHom ℂ) h) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, hpoly]
  have hρ0 : 0 ≤ fsLine1.h z := norm_nonneg (WithLp.toLp 2 z)
  have heqr : ‖eval z (MvPolynomial.map (Int.castRingHom ℂ) g')‖ /
      (‖eval z (MvPolynomial.map (Int.castRingHom ℂ) h')‖ * fsLine1.h z ^ n) =
      ‖eval z (MvPolynomial.map (Int.castRingHom ℂ) g)‖ /
      (‖eval z (MvPolynomial.map (Int.castRingHom ℂ) h)‖ * fsLine1.h z ^ n) := by
    have hn : ‖eval z (MvPolynomial.map (Int.castRingHom ℂ) h)‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hn' : ‖eval z (MvPolynomial.map (Int.castRingHom ℂ) h')‖ ≠ 0 := norm_ne_zero_iff.mpr hz'
    have hnorm := congrArg norm hev
    rw [norm_mul, norm_mul] at hnorm
    by_cases hr : fsLine1.h z ^ n = 0
    · simp [hr]
    · field_simp
      linarith [hnorm]
  rw [heqr]
  exact le_mul_of_one_le_left (div_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (pow_nonneg hρ0 _))) hc
end GroundTheory.Heights₂.Heights.HilbertSamuel.ProjLine
