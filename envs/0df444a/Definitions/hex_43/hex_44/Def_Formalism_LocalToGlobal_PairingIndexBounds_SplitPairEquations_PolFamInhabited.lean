-- Prove2me | Definitions.hex_43.hex_44.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_PolFamInhabited
-- name    : Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_PolFamInhabited
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T02:16:19.831571+00:00
-- url     : https://prove2.me/theorems/43445804-1503-598b-a7b4-2b5308ea9aeb
-- title:
--   Pol Fam Inhabited
-- statement:
--   Definitions and structural lemmas for Pol Fam Inhabited, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/PolFamInhabited.lean

import Definitions.hex_a2.hex_d1.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SplitTripleEquations_EqPOfSplit
import Definitions.hex_04.hex_b3.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_TripleSumIndependence_RightMoveTrianglesHold
import Definitions.hex_29.hex_19.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_SecondConstantHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
namespace Formalism.L2.PairingIndexBounds.Eq
open Formalism.MainNotions
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
end Formalism.L2.PairingIndexBounds.Eq


