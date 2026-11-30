-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeHaar.Chol.contDiffOn_schur
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:24:39.877392+00:00
-- url     : https://prove2.me/submissions/fc938017-ad90-4252-83ad-a0f484a36cce

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_52.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeas
import Definitions.hex_49.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothCholeskyFactor
import Theorems.hex_99.hex_31.Thm_GlobalTheory_CompanionTheory_ConeHaar_Chol_contDiff_entry
import Theorems.hex_3a.hex_f0.Thm_GlobalTheory_CompanionTheory_ConeHaar_Chol_contDiffOn_mat
import Theorems.hex_87.hex_b6.Thm_GlobalTheory_CompanionTheory_ConeHaar_Chol_contDiffOn_col
import Theorems.hex_cf.hex_65.Thm_GlobalTheory_CompanionTheory_ConeHaar_Chol_contDiffOn_star_col
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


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
theorem _root_.solution : ContDiffOn ℝ ∞ (schur (n := n)) {P | P.PosDef} :=
  contDiffOn_mat fun i j =>
    (contDiff_entry i.succ j.succ).contDiffOn.sub ((contDiffOn_col i).mul (contDiffOn_star_col j))
end GlobalTheory.CompanionTheory.ConeHaar.Chol
