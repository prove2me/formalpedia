-- Prove2me | Definitions.hex_f0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PositiveDefiniteUnitSphereMassProof
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PositiveDefiniteUnitSphereMassProof
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T01:21:56.63577+00:00
-- url     : https://prove2.me/theorems/f0027da0-4d36-5671-b2f7-fcc3b0a38a4b
-- title:
--   Positive Definite Unit Sphere Mass Proof
-- statement:
--   Definitions and structural lemmas for Positive Definite Unit Sphere Mass Proof, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/PositiveDefiniteUnitSphereMassProof.lean

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_82.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasurePreservingGlue
import Definitions.hex_c6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFibreFamilyEqAtContinuityPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding GlobalTheory.CompactDualQuot
open scoped ENNReal NNReal
namespace GlobalTheory.SphereMassProof
end GlobalTheory.SphereMassProof


