-- Prove2me | Definitions.hex_af.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitOrInertP
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitOrInertP
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T01:16:43.956546+00:00
-- url     : https://prove2.me/theorems/afd55736-46ea-5c7c-9f32-7616ad0dd0a1
-- title:
--   Split Or Inert P
-- statement:
--   Definitions and structural lemmas for Split Or Inert P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SplitOrInertP.lean

import Definitions.hex_2c.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitInt
import Definitions.hex_23.hex_32.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SbHalfHalfInd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
namespace Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Datum
end Formalism.IndefR.Fin
end


