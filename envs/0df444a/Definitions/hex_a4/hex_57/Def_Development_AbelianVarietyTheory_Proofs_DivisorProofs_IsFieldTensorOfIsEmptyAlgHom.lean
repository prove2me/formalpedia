-- Prove2me | Definitions.hex_a4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFieldTensorOfIsEmptyAlgHom
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFieldTensorOfIsEmptyAlgHom
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T20:03:02.752324+00:00
-- url     : https://prove2.me/theorems/a457591f-74f4-5c2e-a6d7-aaa2638fdd6e
-- title:
--   Is Field Tensor Of Is Empty Alg Hom
-- statement:
--   Definitions and structural lemmas for Is Field Tensor Of Is Empty Alg Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFieldTensorOfIsEmptyAlgHom.lean

import Mathlib
import Definitions.hex_c7.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFieldAdicCompletionTensorOfInert
import Definitions.hex_29.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureUAt
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.HoweLocal
open scoped TensorProduct Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.HoweLocal.Fld
open Polynomial
open scoped IntermediateField
end GlobalTheory.HoweLocal.Fld


