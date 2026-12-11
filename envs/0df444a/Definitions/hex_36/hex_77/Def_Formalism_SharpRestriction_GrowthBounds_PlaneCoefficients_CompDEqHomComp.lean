-- Prove2me | Definitions.hex_36.hex_77.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_CompDEqHomComp
-- name    : Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_CompDEqHomComp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:04:30.168626+00:00
-- url     : https://prove2.me/theorems/3677802a-8987-53d0-88ef-7b10bcbd85f6
-- title:
--   Comp DEq Hom Comp
-- statement:
--   Definitions and structural lemmas for Comp DEq Hom Comp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/CompDEqHomComp.lean

import Definitions.hex_55.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_LowestWeightNonposOffSet
import Definitions.hex_34.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_LevNMonomial
import Definitions.hex_48.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_MemSpanList
import Definitions.hex_95.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_TypeBd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics Formalism.MainNotions.NormalSetCounting
end Formalism.MainNotions.PairMembershipBlocks


