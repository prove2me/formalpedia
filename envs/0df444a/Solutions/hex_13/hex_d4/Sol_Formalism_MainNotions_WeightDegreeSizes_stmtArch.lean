-- Prove2me | solution 1 for Formalism.MainNotions.WeightDegreeSizes.stmtArch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:01:04.076299+00:00
-- url     : https://prove2.me/submissions/c28b4294-4769-4514-838a-897831323599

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
import Theorems.hex_39.hex_0a.Thm_Formalism_MainNotions_WeightDegreeSizes_ellT_ne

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
open Formalism.BasicNotions NumberField
variable {D : D7} {T : ThetaX D}
attribute [instance] LocC.acVc LocC.moVc LocC.acVD LocC.moVD
namespace Formalism.MainNotions.WeightDegreeSizes
theorem _root_.solution {X : ZetaProductPairs.Loc D T} (Y : LocC X) (h : AdmArch Y) : ArchimedeanNonvanishing X := by
  obtain ⟨hS8, hPar, hUnf, hE, hT⟩ := h
  intro u
  obtain ⟨μ, π, φ, F, Φ, pos, h1, h2, h3, h4, h5, h6, hB⟩ := hS8 (T.parOf u) (hPar u)
  obtain ⟨Xp, Yp, hX, hU⟩ := hUnf u μ π φ F Φ pos ⟨h1, h2, h3, h4, h5, h6⟩ hB
  obtain ⟨da0, hda0⟩ := ellT_ne Y hE hT u
  have hY : Yp ≠ 0 := by
    intro h0
    have := hU da0
    rw [h0, mul_zero] at this
    exact mul_ne_zero hda0 hX this
  refine ⟨Xp / Yp, div_ne_zero hX hY, fun da => ?_, da0, hda0⟩
  rw [div_mul_eq_mul_div, eq_div_iff hY, ← hU da, mul_comm]
end Formalism.MainNotions.WeightDegreeSizes
