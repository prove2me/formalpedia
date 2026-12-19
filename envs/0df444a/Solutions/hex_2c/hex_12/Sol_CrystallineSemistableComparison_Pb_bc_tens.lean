-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.bc_tens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T11:08:27.65747+00:00
-- url     : https://prove2.me/submissions/e49749d2-b90f-4138-8f72-137cdb538f11

import Mathlib
import Definitions.hex_7c.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothModelTensorWittComparisonStatement
import Definitions.hex_6f.hex_4c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PullT
import Definitions.hex_64.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PeriodBaseChange_BWMorL
import Definitions.hex_c6.hex_6a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PeriodBaseChange_BcTens
import Theorems.hex_6a.hex_3b.Thm_GlobalTheory_T_smooth_model_tensor_witt_comparison


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.PAlg
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (r : Res l K) (M : Model l K), M.Sm →
    ∀ j n, Tens (WittVector l r.k) (N := fun _ : Unit => AW r) (M := fun _ => (HSW r M j).M n) (M' := Mid.HM r M n j)
      fun _ a y => idA r a • bW r M n j y := fun r M hM j n => GlobalTheory.T.smooth_model_tensor_witt_comparison r M hM j n
end CrystallineSemistableComparison.Pb
