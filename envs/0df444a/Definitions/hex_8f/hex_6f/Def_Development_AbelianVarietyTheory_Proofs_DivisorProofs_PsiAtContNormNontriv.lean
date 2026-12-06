-- Prove2me | Definitions.hex_8f.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiAtContNormNontriv
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiAtContNormNontriv
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T21:05:38.611664+00:00
-- url     : https://prove2.me/theorems/8f6f15e8-fffc-59d1-ad3a-ae60e5eaea0f
-- title:
--   Psi At Cont Norm Nontriv
-- statement:
--   Definitions and structural lemmas for Psi At Cont Norm Nontriv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiAtContNormNontriv.lean

import Mathlib
import Definitions.hex_29.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureUAt
import Definitions.hex_72.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicAddCharNontrivialFinitePlace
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
namespace GlobalTheory.HoweLocal.Psi
end GlobalTheory.HoweLocal.Psi


