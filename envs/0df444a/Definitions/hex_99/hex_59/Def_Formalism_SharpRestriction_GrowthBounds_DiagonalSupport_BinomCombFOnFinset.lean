-- Prove2me | Definitions.hex_99.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_BinomCombFOnFinset
-- name    : Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_BinomCombFOnFinset
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T09:31:03.199385+00:00
-- url     : https://prove2.me/theorems/995986fe-a6de-5c5f-9a32-c78a50f49135
-- title:
--   Binom Comb FOn Finset
-- statement:
--   Definitions and structural lemmas for Binom Comb FOn Finset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/BinomCombFOnFinset.lean

import Definitions.hex_b8.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_DigAbs
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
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
namespace Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.Joints Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.CovariantDegrees
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
end Formalism.MainNotions.Proposition5Numerics


