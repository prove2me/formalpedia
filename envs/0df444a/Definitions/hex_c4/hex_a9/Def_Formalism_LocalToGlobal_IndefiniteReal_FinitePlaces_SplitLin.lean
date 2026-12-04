-- Prove2me | Definitions.hex_c4.hex_a9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitLin
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitLin
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T11:32:55.141082+00:00
-- url     : https://prove2.me/theorems/c4a99e64-4c90-5788-b025-110868337eac
-- title:
--   Split Lin
-- statement:
--   Definitions and structural lemmas for Split Lin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SplitLin.lean

import Definitions.hex_68.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitLem
import Definitions.hex_43.hex_0d.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1600000
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix MeasureTheory NumberField
open scoped TensorProduct
namespace Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
end Formalism.IndefR.Fin
end


