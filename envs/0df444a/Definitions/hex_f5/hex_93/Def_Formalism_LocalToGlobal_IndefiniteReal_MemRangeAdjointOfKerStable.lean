-- Prove2me | Definitions.hex_f5.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable
-- name    : Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T07:51:03.937168+00:00
-- url     : https://prove2.me/theorems/f593e4be-c7e9-554a-9a68-37e86700ad24
-- title:
--   Mem Range Adjoint Of Ker Stable
-- statement:
--   Definitions and structural lemmas for Mem Range Adjoint Of Ker Stable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MemRangeAdjointOfKerStable.lean

import Mathlib
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open scoped InnerProductSpace
noncomputable section
namespace Formalism.IndefR.Cx
open Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace CxData
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A)
end CxData
end Formalism.IndefR.Cx


