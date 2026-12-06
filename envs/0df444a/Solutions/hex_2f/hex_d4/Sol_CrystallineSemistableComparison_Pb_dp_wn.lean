-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.dp_wn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T18:43:45.357177+00:00
-- url     : https://prove2.me/submissions/b45b3cf9-5586-4c95-9bcb-bad9d1ac6b38

import Mathlib
import Definitions.hex_b1.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatAcrisTruncatedWittStatement
import Definitions.hex_41.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittToAcrisIsDPMorphismStatement
import Definitions.hex_48.hex_e5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_TeichmullerCongruence
import Definitions.hex_fb.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PeriodBaseChange_FlatAcr
import Theorems.hex_e7.hex_a2.Thm_GlobalTheory_T_witt_to_acris_isDPMorphism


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
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.PAlg
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (r : Res l K) (n : ℕ), IsDPMorphism (Wc.pd l r.k n) (B.DD true (base l) n) (Mid.wn r n) := @GlobalTheory.T.witt_to_acris_isDPMorphism
end CrystallineSemistableComparison.Pb
