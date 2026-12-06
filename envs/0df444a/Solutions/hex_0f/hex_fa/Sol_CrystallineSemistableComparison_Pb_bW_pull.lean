-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.bW_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:02:17.601785+00:00
-- url     : https://prove2.me/submissions/65f519f8-9850-4c52-8864-2afeb551ffda

import Mathlib
import Definitions.hex_6f.hex_4c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PullT
import Definitions.hex_81.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittComparisonReductionCompatStatement
import Definitions.hex_6d.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittComparisonFrobeniusCompatStatement
import Definitions.hex_8f.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittComparisonGaloisFixedStatement
import Definitions.hex_e3.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittComparisonPullbackCompatStatement
import Definitions.hex_30.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerNuReductionCompatStatement
import Definitions.hex_4c.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerNuFrobeniusCompatStatement
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerNuGaloisCompatStatement
import Definitions.hex_3f.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerNuPullbackCompatStatement
import Definitions.hex_91.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerMuReductionCompatStatement
import Definitions.hex_74.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerMuGaloisCompatStatement
import Definitions.hex_a6.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittAcrisFlatStatement
import Definitions.hex_a5.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisIsAdicCompleteStatement
import Definitions.hex_ac.hex_ce.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_NuPull
import Theorems.hex_f0.hex_0a.Thm_GlobalTheory_T_witt_comparison_pullback_compat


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
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.PAlg
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution (r : Res l K) {M N : Model l K} (u : M.X ⟶ N.X) (hu : u ≫ N.p = M.p) (n j : ℕ) (y : (HSW r N j).M n) :
    pullM r u hu n j (bW r N n j y) = bW r M n j ((Wc.pullS l r.ρ (B.schMap u hu) j).f n y) := by apply GlobalTheory.T.witt_comparison_pullback_compat
end CrystallineSemistableComparison.Pb
