-- Prove2me | solution 1 for GlobalTheory.LowerBoundCompare.lamInputs_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:46:05.721638+00:00
-- url     : https://prove2.me/submissions/9e762a3c-88bd-4aec-912c-3c0e9381f3fc

import Mathlib
import Definitions.hex_c4.hex_32.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHLAM
import Definitions.hex_a3.hex_31.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FrameNormRestrictedDensity
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConjCmHostRootNeSelf
import Definitions.hex_38.hex_17.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotRestrDensityRescale
import Theorems.hex_2d.hex_42.Thm_GlobalTheory_LowerBoundCompare_eq_wsmul_iff
import Theorems.hex_2f.hex_61.Thm_GlobalTheory_LowerBoundCompare_restrDensity_iff
import Theorems.hex_3a.hex_61.Thm_GlobalTheory_LowerBoundCompare_supPTGe_iff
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
theorem solution (h : LawsCore T) (j : ℕ) (hG : GenFrEx (T.Q.Xo j) T.Q.c) (fn : FrameNorms T j)
    (yP : GenericFrames T j) (large₂ : SizeData₂ D) (C A P : ℝ) (ka wL : WeightFamilies.Wt D j) {N : ℕ} (w : Fin (N + 1) → T.R j)
    (n : ℕ) (hka : wtZ (wtA ka) ka.n = n • wtZ (wtA wL) wL.n) :
    (LamInputs h j hG fn yP large₂ C A P wL w n ↔
      ProdInLat h j ka w n ∧ DensityWith h j hG fn yP ka (IsRestr hG) ∧ LamConst j large₂ C A ka P n wL.size) ∧
    (SupPTGe h j hG fn yP ka ↔ DensityWith h j hG fn yP ka (fun _ _ _ => True)) := by
  obtain rfl := (eq_wsmul_iff h ka wL n).1 hka
  exact ⟨and_congr Iff.rfl (and_congr (restrDensity_iff h j hG fn yP _) Iff.rfl), supPTGe_iff h j hG fn yP _⟩
