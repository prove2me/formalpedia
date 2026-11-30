-- Prove2me | Definitions.hex_6a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TwistedPlaceDoubleCosetVolumeAndDisjoint
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_TwistedPlaceDoubleCosetVolumeAndDisjoint
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:44:36.980037+00:00
-- url     : https://prove2.me/theorems/6ad80513-80e6-59ce-be9c-0bdeecdad841
-- title:
--   Twisted Place Double Coset Volume And Disjoint
-- statement:
--   Definitions and structural lemmas for Twisted Place Double Coset Volume And Disjoint, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TwistedPlaceDoubleCosetVolumeAndDisjoint.lean

import Mathlib
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_e0.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasureRealDoubleCosetEqRelIndexConjMulStatement
import Definitions.hex_1c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOpenIsCompactTwoBlockParahoricSubgroupStatement
import Definitions.hex_c9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexTwoBlockParahoricConjTorusDiagElementStatement
import Definitions.hex_87.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexConjUniformizerPowerDiagonalGLReindexStatement
import Definitions.hex_77.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairwiseDisjointParahoricTorusDoubleCosetAntitonStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection
  GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
namespace GlobalTheory.ChainCells
end GlobalTheory.ChainCells


