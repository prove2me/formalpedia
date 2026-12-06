-- Prove2me | Definitions.hex_ae.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedCmData
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedCmData
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T03:02:43.715209+00:00
-- url     : https://prove2.me/theorems/ae507657-0894-5fbe-8c80-789c04ef3d66
-- title:
--   Unramified Cm Data
-- statement:
--   Definitions and structural lemmas for Unramified Cm Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedCmData.lean

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
namespace GlobalTheory.ThKUTr
noncomputable def intRestr {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (σ : E →ₐ[F] E) : 𝓞 E →ₐ[𝓞 F] 𝓞 E :=
  { RingOfIntegers.mapRingHom (σ : E →+* E) with
    commutes' := fun r => by
      apply Subtype.ext
      exact σ.commutes (r : F) }
end GlobalTheory.ThKUTr


