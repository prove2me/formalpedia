-- Prove2me | Definitions.hex_ed.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_ConjLemmas
-- name    : Formalism_LocalToGlobal_IndefiniteReal_ConjLemmas
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:48:30.184297+00:00
-- url     : https://prove2.me/theorems/eda4a5bc-5267-5765-9e6e-90f6d9cf7169
-- title:
--   Conj Lemmas
-- statement:
--   Definitions and structural lemmas for Conj Lemmas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ConjLemmas.lean

import Definitions.hex_b2.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteReal_IsThPKernelSigBase
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.FrobeniusOrbits
namespace Formalism.IndefR.Conj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
end Formalism.IndefR.Conj
end


