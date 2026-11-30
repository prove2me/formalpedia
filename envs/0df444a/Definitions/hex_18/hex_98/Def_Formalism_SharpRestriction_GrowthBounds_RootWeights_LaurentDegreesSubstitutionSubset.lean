-- Prove2me | Definitions.hex_18.hex_98.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LaurentDegreesSubstitutionSubset
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_LaurentDegreesSubstitutionSubset
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T14:28:22.507973+00:00
-- url     : https://prove2.me/theorems/1898744f-5fc4-4ac0-b1e3-2dc454411cbe
-- title:
--   Laurent Degrees Substitution Subset
-- statement:
--   Definitions and structural lemmas for Laurent Degrees Substitution Subset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LaurentDegreesSubstitutionSubset.lean

import Definitions.hex_63.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_SpecialiseGenericMatrixInverse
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
section inv
variable {A : Type*} [CommRing A] {ι : Type*} {n : ℕ} (LL : Letters ι) (S : Set ι)
end inv
end Formalism.MainNotions.G.GLWeightTheory


