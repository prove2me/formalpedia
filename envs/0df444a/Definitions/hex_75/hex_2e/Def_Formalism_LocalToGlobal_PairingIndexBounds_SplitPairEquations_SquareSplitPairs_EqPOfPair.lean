-- Prove2me | Definitions.hex_75.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SquareSplitPairs_EqPOfPair
-- name    : Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SquareSplitPairs_EqPOfPair
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T02:50:48.745532+00:00
-- url     : https://prove2.me/theorems/752ef098-bcaf-5c23-9a24-cd0743f39b9a
-- title:
--   Eq POf Pair
-- statement:
--   Definitions and structural lemmas for Eq POf Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SquareSplitPairs/EqPOfPair.lean

import Definitions.hex_bd.hex_59.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SquareSplitPairs_SqSplitOf
import Definitions.hex_43.hex_44.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_PolFamInhabited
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
namespace Formalism.L2.PairingIndexBounds.Eq.SquareSplitPairs
open Formalism.MainNotions
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
end Formalism.L2.PairingIndexBounds.Eq.SquareSplitPairs


