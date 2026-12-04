-- Prove2me | Definitions.hex_68.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitLem
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitLem
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T02:19:03.535579+00:00
-- url     : https://prove2.me/theorems/68aec0ad-43df-5541-bbbd-faeeec4f5bd8
-- title:
--   Split Lem
-- statement:
--   Definitions and structural lemmas for Split Lem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SplitLem.lean

import Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_AffineProjectionSplitting
import Definitions.hex_23.hex_33.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IpTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open scoped TensorProduct
namespace Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (S T : HSp D)
end Formalism.IndefR.Fin
end


