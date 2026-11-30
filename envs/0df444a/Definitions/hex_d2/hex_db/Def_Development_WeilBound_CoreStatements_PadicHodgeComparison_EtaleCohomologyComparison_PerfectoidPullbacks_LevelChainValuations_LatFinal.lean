-- Prove2me | Definitions.hex_d2.hex_db.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatFinal
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatFinal
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T21:28:47.842736+00:00
-- url     : https://prove2.me/theorems/d2dbbc32-1594-5d63-ac09-47123b0a825f
-- title:
--   Lat Final
-- statement:
--   Definitions and structural lemmas for Lat Final, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/LatFinal.lean

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_2d.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeXiMulDpowSuccStatement
import Definitions.hex_01.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSumStatement
import Definitions.hex_54.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerFiltrationSpanPowStatement
import Definitions.hex_ea.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeDpowClosedOfHyp
import Definitions.hex_1c.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeIdealIffSumStatement
import Definitions.hex_56.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFiltrationComapSpanPowStatement
import Definitions.hex_c1.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIsDPMorphismOfCompat
import Definitions.hex_da.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFiltrationTopEqBot
import Definitions.hex_7b.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFiltrationLTorsionFreeStatement
import Definitions.hex_51.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeNatDividesLPow
import Definitions.hex_49.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFiltrationFg
import Definitions.hex_76.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIdealIsPrime
import Definitions.hex_31.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIdealQuotientChain
import Definitions.hex_ea.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeLPowMemSpanOfNotMem
import Definitions.hex_8d.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIsAdicComplete
import Definitions.hex_04.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIsAdicCompleteL
import Definitions.hex_dd.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFiltrationLAdicClosed
import Definitions.hex_64.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFiltrationAdicClosed
import Definitions.hex_e1.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedPolyLatticeHyp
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
set_option linter.unusedVariables false
noncomputable section
open DividedPowers
namespace CrystallineSemistableComparison.Pb.Lat
section Lat
variable {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ)
end Lat
section Map
variable {W B W' B' : Type} [CommRing W] [CommRing B] [Algebra ℚ B] [CommRing W'] [CommRing B'] [Algebra ℚ B']
  (f : W →+* B) (ξ : W) (f' : W' →+* B') (ξ' : W') (l M : ℕ)
end Map
end CrystallineSemistableComparison.Pb.Lat


