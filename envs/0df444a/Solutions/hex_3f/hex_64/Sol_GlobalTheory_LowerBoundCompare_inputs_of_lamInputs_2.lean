-- Prove2me | solution 2 for GlobalTheory.LowerBoundCompare.inputs_of_lamInputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:51:28.124567+00:00
-- url     : https://prove2.me/submissions/add4f23d-ff0c-4428-84ae-b167f1f481cc

import Mathlib
import Definitions.hex_c4.hex_32.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHLAM
import Definitions.hex_a3.hex_31.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FrameNormRestrictedDensity
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConjCmHostRootNeSelf
import Definitions.hex_38.hex_17.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotRestrDensityRescale
import Theorems.hex_2d.hex_42.Thm_GlobalTheory_LowerBoundCompare_eq_wsmul_iff
import Theorems.hex_ca.hex_5c.Thm_GlobalTheory_LowerBoundCompare_supPTGe_of_restrDensity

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
namespace GlobalTheory.LowerBoundCompare
theorem _root_.solution (h : LawsCore T) (j : ℕ) (hG : GenFrEx (T.Q.Xo j) T.Q.c) (fn : FrameNorms T j)
    (yP : GenericFrames T j) (large₂ : SizeData₂ D) (C A P : ℝ) (ka wL : WeightFamilies.Wt D j) {N : ℕ} (w : Fin (N + 1) → T.R j)
    (n : ℕ) (hka : wtZ (wtA ka) ka.n = n • wtZ (wtA wL) wL.n) (H : LamInputs h j hG fn yP large₂ C A P wL w n) :
    ProdInLat h j ka w n ∧ SupPTGe h j hG fn yP ka ∧ LamConst j large₂ C A ka P n wL.size := by
  obtain rfl := (eq_wsmul_iff h ka wL n).1 hka
  exact ⟨H.1, supPTGe_of_restrDensity h j hG fn yP _ H.2.1, H.2.2⟩
end GlobalTheory.LowerBoundCompare
