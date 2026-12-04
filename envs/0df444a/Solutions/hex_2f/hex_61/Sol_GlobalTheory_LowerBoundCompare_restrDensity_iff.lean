-- Prove2me | solution 1 for GlobalTheory.LowerBoundCompare.restrDensity_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:51:27.980613+00:00
-- url     : https://prove2.me/submissions/76ffb192-321f-4ed8-8810-ec036aefcb4f

import Mathlib
import Definitions.hex_c4.hex_32.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHLAM
import Definitions.hex_a3.hex_31.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FrameNormRestrictedDensity
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConjCmHostRootNeSelf
import Definitions.hex_38.hex_17.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotRestrDensityRescale
import Theorems.hex_bc.hex_66.Thm_Formalism_L2_Pj_evC_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LowerBoundCompare
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.T0 GlobalTheory.IndefiniteRowSideFullHecke.FrameNormRestrictedDensity
variable {D : D7} {T : Core D}
variable (h : LawsCore T) (j : ℕ) (hG : GenFrEx (T.Q.Xo j) T.Q.c) (fn : FrameNorms T j) (yP : GenericFrames T j)
  (ka : WeightFamilies.Wt D j)
namespace GlobalTheory.LowerBoundCompare
theorem _root_.solution : RestrDensity h j hG fn yP ka ↔ DensityWith h j hG fn yP ka (IsRestr hG) := by
  constructor
  · intro H Z F hF hZ
    obtain ⟨F', h1, h2, h3⟩ := H F hF Z hZ
    refine ⟨F', h1, fun h0 => hZ ?_, h2, h3⟩
    have h4 : evC hG Z (F' : T.R j) = evC hG Z (F : T.R j) := h2.1
    rw [← h4, h0]
    exact evC_zero hG Z
  · intro H F hF Z hZ
    obtain ⟨F', h1, -, h2, h3⟩ := H Z F hF hZ
    exact ⟨F', h1, h2, h3⟩
end GlobalTheory.LowerBoundCompare
