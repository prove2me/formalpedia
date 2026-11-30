-- Prove2me | Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T08:35:25.597176+00:00
-- url     : https://prove2.me/theorems/a4579ae9-5098-5ea0-8e7d-fcb25eb7156d
-- title:
--   Valuation Nonneg Iff Integral
-- statement:
--   Definitions and structural lemmas for Valuation Nonneg Iff Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ValuationNonnegIffIntegral.lean

import Definitions.hex_b6.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FockLatticeFiniteSpanning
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
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
def dvrOrderNat (x : O) : ℕ := (IsDiscreteValuationRing.addVal O x).toNat
end Formalism.MainNotions.G.GLWeightTheory


