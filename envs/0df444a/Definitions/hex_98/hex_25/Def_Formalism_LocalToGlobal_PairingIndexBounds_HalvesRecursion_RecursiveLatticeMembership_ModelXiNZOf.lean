-- Prove2me | Definitions.hex_98.hex_25.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_ModelXiNZOf
-- name    : Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_ModelXiNZOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:48:30.881542+00:00
-- url     : https://prove2.me/theorems/98255b1d-fb83-5775-85f2-10d8053d55c0
-- title:
--   Model Xi NZOf
-- statement:
--   Definitions and structural lemmas for Model Xi NZOf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/RecursiveLatticeMembership/ModelXiNZOf.lean

import Definitions.hex_e1.hex_fe.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_Bridge
import Definitions.hex_8e.hex_9a.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_MovesComposeU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace Formalism.L2.PairingIndexBounds.Rec
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Mv Formalism.L2.Th1.H Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
end Formalism.L2.PairingIndexBounds.Rec


