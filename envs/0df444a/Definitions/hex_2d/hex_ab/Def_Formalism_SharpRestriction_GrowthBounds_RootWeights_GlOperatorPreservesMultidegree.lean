-- Prove2me | Definitions.hex_2d.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_GlOperatorPreservesMultidegree
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_GlOperatorPreservesMultidegree
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T10:45:40.771781+00:00
-- url     : https://prove2.me/theorems/2dab3b94-a221-489a-916c-f61c0d103b02
-- title:
--   Gl Operator Preserves Multidegree
-- statement:
--   Definitions and structural lemmas for Gl Operator Preserves Multidegree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/GlOperatorPreservesMultidegree.lean

import Definitions.hex_7e.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivationFinsetSumApply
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
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ}
end Formalism.MainNotions.G.GLWeightTheory


