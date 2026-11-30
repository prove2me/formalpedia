-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.LogarithmSeriesLinearTerm.exlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:41:28.04789+00:00
-- url     : https://prove2.me/submissions/4002b8c7-b026-4e92-bd64-f9a4d35a7dbb

import Definitions.hex_29.hex_74.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffLMulCvFrob
import Definitions.hex_67.hex_c3.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingAt
import Definitions.hex_3f.hex_0d.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingCore
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_28.hex_10.Thm_Formalism_L2_FormalSeriesBounds_FBChart_lg_const
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_eb.hex_3f.Thm_Formalism_L2_FormalSeriesBounds_uncurry_X
import Theorems.hex_9e.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_uncurry_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.LogarithmSeriesLinearTerm
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.LogarithmSeriesLinearTerm
theorem _root_.solution (Y : FBChart C V O dd) (i : Fin dd) :
    MvPowerSeries.subst (fun j => un1 (Y.lg j)) (un1 (Y.ex i)) = (MvPowerSeries.X i : MvPowerSeries (Fin dd) C) := by
  rw [uncurry_comp Y.lg_const, Y.ex_lg]
  exact uncurry_X i
end Formalism.L2.FormalSeriesBounds.LogarithmSeriesLinearTerm
