-- Prove2me | Definitions.hex_ff.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportFrameAlongUnitaryAdelic
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportFrameAlongUnitaryAdelic
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T19:48:56.285415+00:00
-- url     : https://prove2.me/theorems/ff58b556-0ee9-58aa-b1bd-6e0a569ced0b
-- title:
--   Transport Frame Along Unitary Adelic
-- statement:
--   Definitions and structural lemmas for Transport Frame Along Unitary Adelic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TransportFrameAlongUnitaryAdelic.lean

import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
namespace GlobalTheory.St.G.FrMap
end GlobalTheory.St.G.FrMap


