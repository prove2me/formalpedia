-- Prove2me | Definitions.hex_e0.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocChrOfResEtaPow
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocChrOfResEtaPow
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:57:12.702322+00:00
-- url     : https://prove2.me/theorems/e041f670-e954-5e53-be9a-eae9691c777a
-- title:
--   Exists Loc Chr Of Res Eta Pow
-- statement:
--   Definitions and structural lemmas for Exists Loc Chr Of Res Eta Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocChrOfResEtaPow.lean

import Mathlib
import Definitions.hex_29.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureUAt
import Definitions.hex_d5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftECompFinOfAt
import Definitions.hex_a2.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLiftV
import Definitions.hex_a7.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapLiftEEqZero
import Definitions.hex_20.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalNormsOfLiftUFEq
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
noncomputable section
namespace GlobalTheory.HoweLocal
end GlobalTheory.HoweLocal


