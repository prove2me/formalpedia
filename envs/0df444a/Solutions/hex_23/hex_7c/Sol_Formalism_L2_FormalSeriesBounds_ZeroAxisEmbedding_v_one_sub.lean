-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.ZeroAxisEmbedding.v_one_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:21:03.743263+00:00
-- url     : https://prove2.me/submissions/279291d1-08a1-4b08-b949-1183423b310b

import Definitions.hex_3f.hex_0d.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingCore
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
import Definitions.hex_1d.hex_3f.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroMultiplicationPair
import Theorems.hex_e5.hex_97.Thm_Formalism_L2_FormalSeriesBounds_GmExArith_mm_add
import Theorems.hex_bc.hex_be.Thm_Formalism_L2_FormalSeriesBounds_mm_add
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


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
open Formalism.L2.FormalSeriesBounds.ZeroAxisEmbedding
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.ZeroAxisEmbedding
theorem _root_.solution {m : C} (hm : V.MM m) : V.v (1 - m) = 0 := by
  have hm0 : (0 : WithTop ℝ) < V.v m := hm
  have hge : (0 : WithTop ℝ) ≤ V.v (1 - m) := by
    have h := V.v.map_add 1 (-m)
    rw [V.v.map_one, V.v.map_neg, ← sub_eq_add_neg] at h
    exact le_trans (le_min le_rfl hm0.le) h
  apply le_antisymm _ hge
  by_contra h
  push Not at h
  have h1 := mm_add (show V.MM (1 - m) from h) hm
  rw [sub_add_cancel] at h1
  have h2 : (0 : WithTop ℝ) < V.v (1 : C) := h1
  rw [V.v.map_one] at h2
  exact lt_irrefl _ h2
end Formalism.L2.FormalSeriesBounds.ZeroAxisEmbedding
