-- Prove2me | Definitions.hex_3c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitsOrderOfEq
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitsOrderOfEq
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T07:04:55.477312+00:00
-- url     : https://prove2.me/theorems/3c1c5f12-7100-5126-b874-1ddf2604ff35
-- title:
--   Exists Units Order Of Eq
-- statement:
--   Definitions and structural lemmas for Exists Units Order Of Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUnitsOrderOfEq.lean

import Mathlib
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
import Definitions.hex_78.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeWindow
import Definitions.hex_10.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalStageNonemptyStatement
import Definitions.hex_6b.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedDataCharacterStatement
import Definitions.hex_9d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwistEmptyLocalStatement
import Definitions.hex_b6.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAutomorphicUnipotentLabelsStatement
import Definitions.hex_88.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseChangeNonemptyStatement
import Definitions.hex_49.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentThetaDataStatement
import Definitions.hex_77.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficientsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Df
attribute [local instance] GlobalTheory.Mem.Col2.starE
namespace GlobalTheory.MemN
end GlobalTheory.MemN
end


