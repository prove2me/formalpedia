-- Prove2me | Definitions.hex_52.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightDifferenceLeEllOfRep
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightDifferenceLeEllOfRep
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:05:24.995427+00:00
-- url     : https://prove2.me/theorems/52cd8d6b-0c7d-4449-9b78-5cd6f61ca207
-- title:
--   Weight Difference Le Ell Of Rep
-- statement:
--   Definitions and structural lemmas for Weight Difference Le Ell Of Rep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightDifferenceLeEllOfRep.lean

import Definitions.hex_64.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DegreeZeroWeightsBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
end Formalism.MainNotions.G.GLWeightTheory


