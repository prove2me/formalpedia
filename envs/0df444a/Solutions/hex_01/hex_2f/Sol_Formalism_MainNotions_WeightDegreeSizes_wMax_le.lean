-- Prove2me | solution 1 for Formalism.MainNotions.WeightDegreeSizes.wMax_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:11:09.857674+00:00
-- url     : https://prove2.me/submissions/d3c9a44a-558b-48bd-8efb-b0201aaad945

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
import Theorems.hex_7a.hex_b7.Thm_Formalism_MainNotions_WeightDegreeSizes_b_pos
import Theorems.hex_48.hex_4c.Thm_Formalism_MainNotions_WeightDegreeSizes_wSz_eq_wj
import Theorems.hex_d4.hex_ea.Thm_Formalism_MainNotions_WeightDegreeSizes_wj_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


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
theorem _root_.solution (L : SizeData₂ D) (hE : Formalism.MainNotions.SizeEta L) (hS : Formalism.MainNotions.SizeLstar L) (hB : Formalism.MainNotions.SizeBot L)
    (hR : Formalism.MainNotions.SizeRho L) (hLa : Formalism.MainNotions.SizeLa L) : admW D L := by
  have hb := b_pos D L
  unfold admW PDVN.wMax
  rw [Finset.fold_max_le]
  refine ⟨by positivity, fun j hj => ?_⟩
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
  unfold PDVN.wJ
  calc ∑ ρ : D.what₂.Tau, wSz D j ρ ≤ ∑ _ρ : D.what₂.Tau, 2 * L.sc.b :=
        Finset.sum_le_sum fun τ _ => by rw [wSz_eq_wj D j h1 h2]; exact wj_le D L hE hS hB hR hLa j h1 h2 τ
    _ = 2 * (D.R.f : ℝ) * L.sc.b := by
        rw [Finset.sum_const, Finset.card_univ, D.what₂.card_Tau, nsmul_eq_mul]; ring
end Formalism.MainNotions.WeightDegreeSizes
