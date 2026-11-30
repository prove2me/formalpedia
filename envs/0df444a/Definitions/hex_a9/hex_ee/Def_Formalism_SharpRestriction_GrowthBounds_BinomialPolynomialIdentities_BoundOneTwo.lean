-- Prove2me | Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_BoundOneTwo
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_BoundOneTwo
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:55:45.433053+00:00
-- url     : https://prove2.me/theorems/a9eeca57-8bf3-5aed-ae09-597b56b1ba81
-- title:
--   Bound One Two
-- statement:
--   Definitions and structural lemmas for Bound One Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/BoundOneTwo.lean

import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
import Definitions.hex_65.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSumOfParts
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
namespace Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints Formalism.MainNotions.LemmaBAlt
end Formalism.MainNotions.G.ColumnFamilies


