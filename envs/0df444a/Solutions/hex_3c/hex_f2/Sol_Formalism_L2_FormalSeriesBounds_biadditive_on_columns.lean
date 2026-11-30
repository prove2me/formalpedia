-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.biadditive_on_columns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:15:19.469218+00:00
-- url     : https://prove2.me/submissions/1d695b67-0929-4c78-a9c2-8ce4f65491e1

import Definitions.hex_5e.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_MixedCoefficientClosed
import Definitions.hex_fa.hex_6c.Def_Formalism_LocalToGlobal_CharacterGerms_FirstPartialLawAtPoints
import Definitions.hex_b9.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_ConstantCoeffUnshiftLogarithm
import Theorems.hex_78.hex_c6.Thm_Formalism_L2_FormalSeriesBounds_SelfConjDifferentials_biInt_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution : BiadditiveOnColumns := by
  intro C _ _ V O _ _ dd Y d _ I0 _ p
  exact SelfConjDifferentials.biInt_self Y p
end Formalism.L2.FormalSeriesBounds
