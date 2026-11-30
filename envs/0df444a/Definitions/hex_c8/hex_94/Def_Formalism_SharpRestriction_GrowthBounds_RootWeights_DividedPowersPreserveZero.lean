-- Prove2me | Definitions.hex_c8.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DividedPowersPreserveZero
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_DividedPowersPreserveZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:00:56.549396+00:00
-- url     : https://prove2.me/theorems/c89419fc-dd2b-55dd-8e94-0351ecc39598
-- title:
--   Divided Powers Preserve Zero
-- statement:
--   Definitions and structural lemmas for Divided Powers Preserve Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DividedPowersPreserveZero.lean

import Definitions.hex_b6.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FockLatticeFiniteSpanning
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
namespace Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
section good
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
def DividedPowersPreserve (Q : V → Prop) (D : Module.End K V) : Prop :=
  ∀ (k : ℕ) (x : V), Q x → Q (((k.factorial : K)⁻¹) • (D ^ k) x)
end good
end Formalism.MainNotions.G.GLWeightTheory


