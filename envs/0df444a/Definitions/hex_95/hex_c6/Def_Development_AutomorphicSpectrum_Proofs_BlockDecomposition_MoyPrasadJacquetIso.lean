-- Prove2me | Definitions.hex_95.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MoyPrasadJacquetIso
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MoyPrasadJacquetIso
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T04:40:17.653723+00:00
-- url     : https://prove2.me/theorems/95c687c4-71b7-5cb0-9104-caa7a3e2f1cc
-- title:
--   Moy Prasad Jacquet Iso
-- statement:
--   Definitions and structural lemmas for Moy Prasad Jacquet Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MoyPrasadJacquetIso.lean

import Mathlib
import Definitions.hex_c9.hex_8a.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MetaplecticLowRank_LowC
import Definitions.hex_67.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFixedMkEqOfCommute
import Definitions.hex_52.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FixedInjSmooth
import Definitions.hex_c1.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenGx
import Definitions.hex_e7.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactParahoricSubgroupStatement
import Definitions.hex_26.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParahoricLeviUnipotentLowerStatement
import Definitions.hex_b3.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralTorusContractsLowerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.MoyPrasadTop
open PositivityTheory.LowerBoundConstant GlobalTheory GlobalTheory.Published GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead Topology
end GlobalTheory.CompanionTheory.MoyPrasadTop
end


