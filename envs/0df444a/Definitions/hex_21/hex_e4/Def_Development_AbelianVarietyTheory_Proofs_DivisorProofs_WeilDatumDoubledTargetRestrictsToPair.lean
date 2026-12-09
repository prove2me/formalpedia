-- Prove2me | Definitions.hex_21.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumDoubledTargetRestrictsToPair
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumDoubledTargetRestrictsToPair
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-09T17:52:50.433727+00:00
-- url     : https://prove2.me/theorems/21e42643-523e-5cb5-8d50-feb5efe66a32
-- title:
--   Weil Datum Doubled Target Restricts To Pair
-- statement:
--   Definitions and structural lemmas for Weil Datum Doubled Target Restricts To Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilDatumDoubledTargetRestrictsToPair.lean

import Mathlib
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
import Definitions.hex_42.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeltaTApply
import Definitions.hex_e1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionHeisenbergInvariant
import Definitions.hex_02.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaFunctionDoublingThetaTensorCMStatement
import Definitions.hex_50.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergOpDoubledGramDoublingThetaTensorStatement
import Definitions.hex_e4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumDoubleSpaceActsUnitScalarSeesawCM
import Definitions.hex_f4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCharEqOneOfTrivialRationalSplitPlace
import Definitions.hex_fd.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvariantFormDoubledSpaceSplitPlaceStatement
import Definitions.hex_a8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousUnitaryDiagonalEmbeddingDoubledStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix ComplexConjugate
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
namespace GlobalTheory.DblTargetRestrictCore
end GlobalTheory.DblTargetRestrictCore


