-- Prove2me | Definitions.hex_0e.hex_32.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDual
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDual
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T02:03:22.400919+00:00
-- url     : https://prove2.me/theorems/0e3256e3-332e-59ba-b5cd-b6bd028881cb
-- title:
--   Place Dual
-- statement:
--   Definitions and structural lemmas for Place Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PlaceDual.lean

import Definitions.hex_2c.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitInt
import Definitions.hex_13.hex_a7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceLatDualIiiOf
import Definitions.hex_f4.hex_39.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualB
import Definitions.hex_5c.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsNatIntFMat
import Definitions.hex_f4.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualBIv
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


