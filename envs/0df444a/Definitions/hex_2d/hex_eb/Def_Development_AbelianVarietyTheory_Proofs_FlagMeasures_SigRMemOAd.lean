-- Prove2me | Definitions.hex_2d.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigRMemOAd
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigRMemOAd
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:54:14.933581+00:00
-- url     : https://prove2.me/theorems/2deb9329-5890-5f29-974a-f205892895ed
-- title:
--   Sig RMem OAd
-- statement:
--   Definitions and structural lemmas for Sig RMem OAd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SigRMemOAd.lean

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_9e.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicPropertiesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
namespace GlobalTheory.St.G.IotaConj
end GlobalTheory.St.G.IotaConj


