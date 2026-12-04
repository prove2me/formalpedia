-- Prove2me | Definitions.hex_b5.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatSelf
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatSelf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T03:32:06.48872+00:00
-- url     : https://prove2.me/theorems/b57cbc0e-e4f4-574a-a495-ee60743b779f
-- title:
--   Lat Self
-- statement:
--   Definitions and structural lemmas for Lat Self, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/LatSelf.lean

import Definitions.hex_a9.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatOAnnIffOf
import Definitions.hex_9d.hex_80.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_GlobalDual
import Definitions.hex_9e.hex_ad.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatSDa
import Definitions.hex_0e.hex_32.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDual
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


