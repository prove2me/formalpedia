-- Prove2me | Definitions.hex_19.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KuennethProductLocalCoordsStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KuennethProductLocalCoordsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T21:05:03.688874+00:00
-- url     : https://prove2.me/theorems/1907d409-b3a9-556f-81a2-7f1e2f67c5b2
-- title:
--   Kuenneth Product Local Coords Statement
-- statement:
--   Definitions and structural lemmas for Kuenneth Product Local Coords Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KuennethProductLocalCoordsStatement.lean

import Mathlib
import Definitions.hex_b6.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KuennethProductLocalCoords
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


