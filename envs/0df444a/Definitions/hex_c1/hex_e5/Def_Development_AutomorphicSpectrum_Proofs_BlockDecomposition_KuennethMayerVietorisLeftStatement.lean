-- Prove2me | Definitions.hex_c1.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KuennethMayerVietorisLeftStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KuennethMayerVietorisLeftStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T21:10:55.438338+00:00
-- url     : https://prove2.me/theorems/c1e53cde-5f05-5f1a-9072-57d887a1e56b
-- title:
--   Kuenneth Mayer Vietoris Left Statement
-- statement:
--   Definitions and structural lemmas for Kuenneth Mayer Vietoris Left Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KuennethMayerVietorisLeftStatement.lean

import Mathlib
import Definitions.hex_ef.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KuennethMayerVietorisLeft
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeXD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct DirectSum GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT GlobalTheory.CompanionTheory.KunGlue


