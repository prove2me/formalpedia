-- Prove2me | solution 2 for PositivityTheory.RgBcC.Cxe.frame_zero_contDiffOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:25:05.901156+00:00
-- url     : https://prove2.me/submissions/c6785ca9-3db8-4b18-9eeb-0b7f9e31bdca

import Definitions.hex_72.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_ContDiffOnMatrixIff
import Definitions.hex_1c.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_ContDiffConjTranspose
import Theorems.hex_c8.hex_bb.Thm_PositivityTheory_RgBcC_Cxe_contDiffOn_kron
import Theorems.hex_e0.hex_2b.Thm_PositivityTheory_RgBcC_Cxe_contDiffOn_transpose
import Theorems.hex_72.hex_2a.Thm_PositivityTheory_RgBcC_Cxe_contDiff_Mt
import Theorems.hex_5b.hex_f6.Thm_PositivityTheory_RgBcC_Cxe_rhoW_contDiffOn
import Theorems.hex_68.hex_f1.Thm_PositivityTheory_RgBcC_Cxe_contDiffOn_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff Kronecker
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxe
open PositivityTheory.RgTw (Mat hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option linter.unusedSectionVars false
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {n : ℕ}
namespace PositivityTheory.RgBcC.Cxe
theorem _root_.solution (hR : RmLaws) (hD : GamDer) (lam : Fin n → ℤ) : ContDiffOn ℝ ∞ (fr0 lam) (GLs n) := by
  have hg : ContDiff ℝ ∞ (gamM (n := n)) := (hD n).1.restrict_scalars ℝ
  have hinv : ContDiffOn ℝ ∞ (fun x : Mat n => (Mt x⁻¹)ᵀ) (GLs n) :=
    contDiffOn_transpose (contDiff_Mt.comp_contDiffOn contDiffOn_inv)
  exact contDiffOn_kron (hg.comp_contDiffOn hinv) (rhoW_contDiffOn hR lam)
end PositivityTheory.RgBcC.Cxe
