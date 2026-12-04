-- Prove2me | Definitions.hex_78.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicativeInnerProductModel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicativeInnerProductModel
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T11:31:50.686371+00:00
-- url     : https://prove2.me/theorems/7887052a-1ff8-54f8-853f-b27e62714d4b
-- title:
--   Multiplicative Inner Product Model
-- statement:
--   Definitions and structural lemmas for Multiplicative Inner Product Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiplicativeInnerProductModel.lean

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SchurPolar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
end GlobalTheory.SchurPolar


