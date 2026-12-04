-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatCHyp.xiB_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:30:03.247628+00:00
-- url     : https://prove2.me/submissions/c63f6d60-89e9-4f40-a000-3df4d2175cfb

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_85.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsAdicCompleteOfEquiv
import Theorems.hex_98.hex_70.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_irreducible_wittToBDeRhamPlus
import Theorems.hex_63.hex_e5.Thm_GroundTheory_PAdicHodge_irreducible_wittToBDeRhamPlus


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
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCHyp
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.LatCHyp
theorem _root_.solution : xiB l ≠ 0 :=
  (IsPerfectoidField.irreducible_wittToBDeRhamPlus (K := ℂ_[l]) (p := l) (ker_theta0 (l := l))).ne_zero
end GlobalTheory.CompanionTheory.LatCHyp
