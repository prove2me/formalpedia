-- Prove2me | solution 2 for Formalism.L2.FormalSeriesBounds.SelfLinear.mm_pow_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:08:41.713711+00:00
-- url     : https://prove2.me/submissions/4c229877-4c58-4415-8ec7-46bd0b55cf84

import Definitions.hex_67.hex_c3.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingAt
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Definitions.hex_3b.hex_94.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePStartSelf
import Definitions.hex_1c.hex_3f.Def_Formalism_LocalToGlobal_CharacterGerms_MmOfUnitMul
import Theorems.hex_6c.hex_37.Thm_Formalism_BaseCaseIdentities_OrdGE_sub
import Theorems.hex_df.hex_44.Thm_Formalism_L2_FormalSeriesBounds_InL_sub
import Theorems.hex_9b.hex_08.Thm_Formalism_L2_FormalSeriesBounds_IndAr_mm_pow
import Theorems.hex_16.hex_85.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_sub
import Theorems.hex_8a.hex_79.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_add_pow
import Theorems.hex_d2.hex_9e.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_pow
import Theorems.hex_37.hex_4a.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_sub
import Theorems.hex_49.hex_85.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_Tends_sub
import Theorems.hex_65.hex_f0.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sub
import Theorems.hex_bc.hex_be.Thm_Formalism_L2_FormalSeriesBounds_mm_add
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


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
open Formalism.L2.FormalSeriesBounds.SelfLinear
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MaximalIdealCongruence RowTiePE0 RowTiePProj RowTiePLSmall
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.SelfLinear
theorem _root_.solution {A B : C} (hA : V.Ge 0 A) (hB : V.Ge 0 B) (h : V.MM (A - B)) : V.MM (A ^ V.l - B ^ V.l) := by
  have h1 := mm_add_pow (V := V) hB (hA.sub hB)
  have h2 : V.MM ((A - B) ^ V.l) := mm_pow h V.l_prime.ne_zero
  have e : A ^ V.l - B ^ V.l = ((B + (A - B)) ^ V.l - B ^ V.l - (A - B) ^ V.l) + (A - B) ^ V.l := by
    rw [add_sub_cancel]; ring
  rw [e]
  exact mm_add h1 h2
end Formalism.L2.FormalSeriesBounds.SelfLinear
