-- Prove2me | Definitions.hex_9d.hex_80.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_GlobalDual
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_GlobalDual
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T02:20:09.246605+00:00
-- url     : https://prove2.me/theorems/9d809dde-1374-5dae-9fd8-52280580f51d
-- title:
--   Global Dual
-- statement:
--   Definitions and structural lemmas for Global Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/GlobalDual.lean

import Definitions.hex_7c.hex_ab.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_GlobalDualOfBasis
import Definitions.hex_29.hex_8b.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsNatSmulSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField
open scoped TensorProduct
namespace Formalism.IndefR.Fin.PDA
open Formalism.IndefR.Fin Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
end Formalism.IndefR.Fin.PDA
end


