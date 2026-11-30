-- Prove2me | solution 1 for Formalism.MainNotions.WeightDegreeSizes.onsz_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:20:00.615594+00:00
-- url     : https://prove2.me/submissions/77d0ba3c-d929-44a2-9836-0b69af2641b6

import Mathlib
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_e2.hex_68.Def_Formalism_SharpRestriction_Divisibility_JumpSets
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Theorems.hex_97.hex_dc.Thm_Formalism_MainNotions_WeightDegreeSizes_x_pos
import Theorems.hex_53.hex_be.Thm_Formalism_MainNotions_WeightDegreeSizes_B_zero_shape_eq_index
import Theorems.hex_ae.hex_d8.Thm_Formalism_MainNotions_WeightDegreeSizes_Nc_nonneg
import Theorems.hex_7a.hex_b7.Thm_Formalism_MainNotions_WeightDegreeSizes_b_pos
import Theorems.hex_17.hex_4b.Thm_Formalism_MainNotions_WeightDegreeSizes_log_k_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WeightDegreeSizes
open Formalism.BasicNotions Formalism.BasicNotions.DV
variable (D : D7)
namespace Formalism.MainNotions.WeightDegreeSizes
theorem _root_.solution (L : SizeData₂ D) (hK : Formalism.MainNotions.SizeK L) (hW : admW D L) : OntoSizeBound D L (11 / L.sc.eps) 1 := by
  have hx := x_pos D L
  have he := L.sc.eps_pos
  have hb := b_pos D L
  have hlk := log_k_le D L hK
  have hl0 : 0 ≤ Real.log L.sc.x := Real.log_nonneg L.sc.one_lt_alt.le
  have hlx : Real.log L.sc.x ≤ L.sc.x ^ L.sc.eps / L.sc.eps := Real.log_le_rpow_div hx.le he
  have hP : 1 ≤ L.sc.x ^ L.sc.eps := Real.one_le_rpow L.sc.one_lt_alt.le he.le
  have hf : (0 : ℝ) ≤ (D.R.f : ℝ) := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ (D.R.m : ℝ) := Nat.cast_nonneg _
  unfold OntoSizeBound onCore
  rw [one_mul]
  set P := L.sc.x ^ L.sc.eps with hPdef
  have hL : L.sc.L = P := rfl
  rw [hL]
  set lx := Real.log L.sc.x
  set Q := (D.R.f : ℝ) * (D.R.m : ℝ) * L.sc.b with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have s1 : P * Real.log (D.R.k : ℝ) * (D.R.m : ℝ) * PDVN.wMax D ≤ P * (5 * lx) * (D.R.m : ℝ) * (2 * (D.R.f : ℝ) * L.sc.b) := by
    have a1 : P * Real.log (D.R.k : ℝ) * (D.R.m : ℝ) ≤ P * (5 * lx) * (D.R.m : ℝ) := by gcongr
    have a0 : 0 ≤ P * (5 * lx) * (D.R.m : ℝ) := by positivity
    have w0 : 0 ≤ PDVN.wMax D := by
      unfold PDVN.wMax
      exact (Finset.le_fold_max 0).2 (Or.inl le_rfl)
    calc _ ≤ P * (5 * lx) * (D.R.m : ℝ) * PDVN.wMax D := mul_le_mul_of_nonneg_right a1 w0
      _ ≤ _ := mul_le_mul_of_nonneg_left hW a0
  have s2 : P * (5 * lx) * (D.R.m : ℝ) * (2 * (D.R.f : ℝ) * L.sc.b) + Q * lx = Q * lx * (10 * P + 1) := by
    rw [hQ]; ring
  have s3 : Q * lx * (10 * P + 1) ≤ Q * (P / L.sc.eps) * (11 * P) := by
    have : 10 * P + 1 ≤ 11 * P := by linarith
    have h5 : 0 ≤ P / L.sc.eps := by positivity
    gcongr
  have s4 : Q * (P / L.sc.eps) * (11 * P) = 11 / L.sc.eps * P * L.B0 := by
    rw [B_zero_shape_eq_index, ← hPdef, hQ]; field_simp
  have s5 : 11 / L.sc.eps * P * L.B0 ≤ 11 / L.sc.eps * P * (L.B0 + L.Nc) := by
    have := Nc_nonneg D L
    have h6 : 0 ≤ 11 / L.sc.eps * P := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) h6
  linarith
end Formalism.MainNotions.WeightDegreeSizes
