-- Prove2me | Definitions.hex_1d.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdFormFromEquivariant
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdFormFromEquivariant
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T03:42:12.433065+00:00
-- url     : https://prove2.me/theorems/1daea043-8a3b-5a9f-8972-76e2b73a81bb
-- title:
--   Ad Form From Equivariant
-- statement:
--   Definitions and structural lemmas for Ad Form From Equivariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdFormFromEquivariant.lean

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_09.hex_4a.Def_Formalism_LocalToGlobal_HermitianForms_FramesLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.Forms Formalism.UG Matrix NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
namespace GlobalTheory
end GlobalTheory


