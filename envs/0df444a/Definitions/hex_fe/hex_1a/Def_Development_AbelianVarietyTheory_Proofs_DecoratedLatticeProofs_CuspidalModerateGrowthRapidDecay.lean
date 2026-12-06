-- Prove2me | Definitions.hex_fe.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CuspidalModerateGrowthRapidDecay
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CuspidalModerateGrowthRapidDecay
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T17:51:24.939151+00:00
-- url     : https://prove2.me/theorems/fe1a8010-3901-5400-bc98-c656a5bbf451
-- title:
--   Cuspidal Moderate Growth Rapid Decay
-- statement:
--   Definitions and structural lemmas for Cuspidal Moderate Growth Rapid Decay, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CuspidalModerateGrowthRapidDecay.lean

import Mathlib
import Definitions.hex_e9.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRealCoord
import Definitions.hex_31.hex_01.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodInst
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_16.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormLeOfCuspidalVariationUnipotentRadicalStatement
import Definitions.hex_76.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IteratedGainRapidDecayStatement
import Definitions.hex_9f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MeanValueIneqRightTranslateRealPointNearOneStatement
import Definitions.hex_ca.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicUnitaryEveryPointHasCuspScaleStatement
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RightDerivativeSmoothCuspidalSameLevelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta MeasureTheory NumberField Matrix GlobalTheory.CuspGeo
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CuspGeo
end GlobalTheory.CuspGeo


