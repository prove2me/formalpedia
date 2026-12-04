-- Prove2me | Definitions.hex_c0.hex_70.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LiftsCart
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LiftsCart
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:10:22.48189+00:00
-- url     : https://prove2.me/theorems/c07081f7-1aef-584c-b730-e4859f5e1849
-- title:
--   Lifts Cart
-- statement:
--   Definitions and structural lemmas for Lifts Cart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/LiftsCart.lean

import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.IndefR.Fin.Lifts
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Matrix Formalism.L2.Theta
open scoped ComplexOrder
open Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
end Formalism.IndefR.Fin.Lifts
namespace Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Formalism.IndefR.Fin
end


