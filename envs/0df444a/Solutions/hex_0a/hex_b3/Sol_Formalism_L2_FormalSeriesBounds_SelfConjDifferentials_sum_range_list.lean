-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfConjDifferentials.sum_range_list
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:24:25.736124+00:00
-- url     : https://prove2.me/submissions/8f66a6b2-90b6-420e-814d-9183544e0a77

import Definitions.hex_5e.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_MixedCoefficientClosed
import Definitions.hex_fa.hex_6c.Def_Formalism_LocalToGlobal_CharacterGerms_FirstPartialLawAtPoints
import Definitions.hex_b9.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_ConstantCoeffUnshiftLogarithm
import Theorems.hex_df.hex_bb.Thm_Formalism_BaseCaseIdentities_HasWt_sum
import Theorems.hex_ff.hex_a4.Thm_Formalism_BaseCaseIdentities_HasWt_zero
import Theorems.hex_fc.hex_59.Thm_Formalism_BaseCaseIdentities_OrdGE_sum
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_82.hex_79.Thm_Formalism_L2_FormalSeriesBounds_InL_sum
import Theorems.hex_f4.hex_82.Thm_Formalism_L2_FormalSeriesBounds_InL_zero
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_99.hex_6e.Thm_Formalism_L2_FormalSeriesBounds_VP_GoodPt_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_a0.hex_94.Thm_ReciprocityTheory_PGsh_Up_MulStable_sum
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.SelfConjDifferentials
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.SelfConjDifferentials
theorem _root_.solution {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.range n, f k = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]
    simp
end Formalism.L2.FormalSeriesBounds.SelfConjDifferentials
