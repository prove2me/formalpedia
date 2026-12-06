-- Prove2me | Definitions.hex_7e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnLocOpsMemberNonsplit
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnLocOpsMemberNonsplit
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T21:10:38.812813+00:00
-- url     : https://prove2.me/theorems/7e63d1b5-7023-51a6-8bcb-6bad36251259
-- title:
--   Is Cont On Loc Ops Member Nonsplit
-- statement:
--   Definitions and structural lemmas for Is Cont On Loc Ops Member Nonsplit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsContOnLocOpsMemberNonsplit.lean

import Mathlib
import Definitions.hex_29.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureUAt
import Definitions.hex_ab.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplementaryAdelicSchwartzRestFunction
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
open scoped Classical
namespace GlobalTheory.HoweLocal
end GlobalTheory.HoweLocal


