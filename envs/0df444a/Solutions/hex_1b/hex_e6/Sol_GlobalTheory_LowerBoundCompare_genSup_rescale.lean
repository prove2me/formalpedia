-- Prove2me | solution 1 for GlobalTheory.LowerBoundCompare.genSup_rescale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:48:55.48409+00:00
-- url     : https://prove2.me/submissions/18e04fc3-359e-4fa8-84f4-8d124f50388d

import Mathlib
import Definitions.hex_c4.hex_32.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHLAM
import Definitions.hex_a3.hex_31.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FrameNormRestrictedDensity
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConjCmHostRootNeSelf
import Definitions.hex_38.hex_17.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotRestrDensityRescale
import Theorems.hex_61.hex_d6.Thm_GlobalTheory_LowerBoundCompare_genNorm_rescale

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
variable {j : ℕ}
namespace GlobalTheory.LowerBoundCompare
theorem _root_.solution (hG : GenFrEx (T.Q.Xo j) T.Q.c) (fn : FrameNorms T j) (yP : GenericFrames T j)
    (ka : WeightFamilies.Wt D j) (a : T.Q.c.F) (f : T.R j) (Z : Comp (T.Q.Xo j) T.Q.c) (σ : T.Q.c.F →+* ℂ) :
    genSup hG (rescale fn a) yP ka f Z σ = ‖σ a‖ ^ ka.n * genSup hG fn yP ka f Z σ := by
  unfold genSup
  rw [Real.mul_iSup_of_nonneg (by positivity)]
  refine iSup_congr fun P => ?_
  have hP : sgOf (P : Om Z →+* ℂ) = σ := P.2
  rw [genNorm_rescale, hP]
end GlobalTheory.LowerBoundCompare
