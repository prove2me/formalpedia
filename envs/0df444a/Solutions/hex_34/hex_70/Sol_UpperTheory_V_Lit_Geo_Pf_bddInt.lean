-- Prove2me | solution 1 for UpperTheory.V.Lit.Geo.Pf.bddInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:56:39.289083+00:00
-- url     : https://prove2.me/submissions/9ce2c6f6-eeb3-4eef-b7f8-bcdcceeebe02

import Definitions.hex_64.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PairDefs
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_62.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PfBddInt
import Theorems.hex_b8.hex_92.Thm_GlobalTheory_CovolGL_isFiniteMeasure_quotMeasure
import Theorems.hex_10.hex_c3.Thm_GlobalTheory_CuspQuot_memL2_of_bound
import Theorems.hex_0b.hex_96.Thm_GlobalTheory_CuspRep_CuspidalL2GL_leftInv_latticeGL
import Theorems.hex_e6.hex_25.Thm_GlobalTheory_Cusp_Cocompact_integrable
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_73.hex_92.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_integrable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Lit.Geo
namespace UpperTheory.V.Lit.Geo.Pf
theorem _root_.solution :
    UpperTheory.V.Lit.Geo.Pf.BddInt := by
  intro E _ _ _ a μ _ F hF ⟨C, hC⟩
  haveI := GlobalTheory.CovolGL.isFiniteMeasure_quotMeasure E a μ
  have h := GlobalTheory.CuspQuot.memL2_of_bound (μ := μ) hF.cont
    (GlobalTheory.CuspRep.CuspidalL2GL.leftInv_latticeGL hF.left hF.centre) hC
  exact ⟨h.2.integrable one_le_two, h⟩
end UpperTheory.V.Lit.Geo.Pf
