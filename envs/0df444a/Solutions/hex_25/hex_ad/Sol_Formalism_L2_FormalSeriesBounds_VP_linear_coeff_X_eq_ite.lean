-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.linear_coeff_X_eq_ite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:57:34.868686+00:00
-- url     : https://prove2.me/submissions/40bc1a18-13e0-44b2-8e1b-1c67a9026ee1

import Definitions.hex_24.hex_e5.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieValCr
import Definitions.hex_18.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_LinearCoeffSubstChainRule
import Theorems.hex_25.hex_f9.Thm_Formalism_L2_FormalSeriesBounds_VP_linear_coeff_eq_coeff_single
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst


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
open Formalism.L2.FormalSeriesBounds.VP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {τ τ' : Type}
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution {σ : Type} (m j : σ) : lin1 (MvPowerSeries.X m : MvPowerSeries σ C) j = if m = j then 1 else 0 := by
  rw [linear_coeff_eq_coeff_single, MvPowerSeries.coeff_X]
  by_cases h : m = j
  · subst h
    simp
  · rw [if_neg h, if_neg]
    intro h'
    exact h ((Finsupp.single_left_inj one_ne_zero).mp h').symm
end Formalism.L2.FormalSeriesBounds.VP
