-- Prove2me | Definitions.hex_55.hex_70.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DividedPowerMonomialExpansion
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_DividedPowerMonomialExpansion
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:08:46.343283+00:00
-- url     : https://prove2.me/theorems/55706c9b-2070-4d87-869d-288628acb347
-- title:
--   Divided Power Monomial Expansion
-- statement:
--   Definitions and structural lemmas for Divided Power Monomial Expansion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DividedPowerMonomialExpansion.lean

import Definitions.hex_13.hex_1d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DividedPowerPadicValuationBound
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
def dividedPowerTermCoefficient {ι : Type} {n : ℕ} (LL : Letters ι) (a b : Fin n) (m : ι × Fin n →₀ ℕ) (f : ι →₀ ℕ) (l : ι) : ℤ :=
  if LL.vec l then ((m (l, b)).choose (f l) : ℤ) else (-1 : ℤ) ^ (f l) * ((m (l, a)).choose (f l) : ℤ)
end Formalism.MainNotions.G.GLWeightTheory


