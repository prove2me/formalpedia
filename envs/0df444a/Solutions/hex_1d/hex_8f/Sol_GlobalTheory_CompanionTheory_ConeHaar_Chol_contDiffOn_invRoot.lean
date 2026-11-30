-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeHaar.Chol.contDiffOn_invRoot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:35:03.926134+00:00
-- url     : https://prove2.me/submissions/99afa275-91df-4b4e-9976-2ff7070c0782

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_52.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeas
import Definitions.hex_49.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothCholeskyFactor
import Theorems.hex_75.hex_d5.Thm_GlobalTheory_CompanionTheory_ConeHaar_Chol_lead_pos
import Theorems.hex_58.hex_61.Thm_GlobalTheory_CompanionTheory_ConeHaar_Chol_contDiffOn_root

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology Filter
open scoped ContDiff ENNReal ComplexOrder Pointwise
open PositivityTheory.RgTw (Mat G hb)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.ConeHaar
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeHaar GlobalTheory.CompanionTheory.ConeHaar.Chol
variable {n m k : ℕ}
namespace GlobalTheory.CompanionTheory.ConeHaar.Chol
theorem _root_.solution :
    ContDiffOn ℝ ∞ (fun P : Mat (n + 1) => ((invRoot P : ℝ) : ℂ)) {P | P.PosDef} :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn
    (contDiffOn_root.inv fun _ hP => (Real.sqrt_pos.2 (lead_pos hP)).ne')
end GlobalTheory.CompanionTheory.ConeHaar.Chol
