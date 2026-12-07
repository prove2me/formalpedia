-- Prove2me | solution 2 for Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.second_coord_mul_inner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T20:48:48.145232+00:00
-- url     : https://prove2.me/submissions/9c636c78-681c-4397-8b3a-decafb18613c

import Definitions.hex_5b.hex_9c.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalOfNondegenerateOfUnitSeriesIntegral
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Theorems.hex_18.hex_0c.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_ex_add
import Theorems.hex_fd.hex_10.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_ex_zero
import Theorems.hex_69.hex_da.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_ex_sum
import Theorems.hex_ed.hex_14.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_height_multiple_constantCoeff
import Theorems.hex_5e.hex_d6.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_first_partial_unit_eq_exp
import Theorems.hex_0c.hex_2d.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_sum_height_telescope
import Theorems.hex_af.hex_44.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_h_const
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_dd.hex_01.Thm_ReciprocityTheory_PGsh_Up_u1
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
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C]
variable {dd : ℕ}
variable {V : VF C} {O : Type} [CommRing O] [StarRing O]
namespace Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
theorem _root_.solution (Y : FBChart C V O dd) : Y.u1 * ∏ i ∈ Finset.range (V.l - 1), p1 Y (i + 1) = 1 := by
  have hl : 1 ≤ V.l := V.l_prime.one_lt.le
  have hu : Y.u1 = ex (gg Y V.l - (V.l : C) • Y.h) := rfl
  have hE : ∀ i, constantCoeff (gg Y (i + 1) + Y.h - gg Y (i + 1 + 1)) = 0 := fun i => by
    rw [map_sub, map_add, height_multiple_constantCoeff, height_multiple_constantCoeff, h_const]; simp
  have hprod : ∏ i ∈ Finset.range (V.l - 1), p1 Y (i + 1) =
      ex (∑ i ∈ Finset.range (V.l - 1), (gg Y (i + 1) + Y.h - gg Y (i + 1 + 1))) := by
    rw [ex_sum _ _ hE]
    exact Finset.prod_congr rfl fun i _ => first_partial_unit_eq_exp Y (i + 1)
  have hU0 : constantCoeff (gg Y V.l - (V.l : C) • Y.h) = 0 := by
    rw [map_sub, height_multiple_constantCoeff, show (V.l : C) • Y.h = ((V.l : ℕ) : PS C 2 dd) * Y.h by
      rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul], map_mul, h_const, mul_zero, sub_zero]
  have hS0 : constantCoeff (∑ i ∈ Finset.range (V.l - 1), (gg Y (i + 1) + Y.h - gg Y (i + 1 + 1))) = 0 := by
    rw [map_sum]; exact Finset.sum_eq_zero fun i _ => hE i
  rw [hu, hprod, ← ex_add _ _ hU0 hS0, sum_height_telescope Y V.l hl]
  have key : ∀ (A B : PS C 2 dd) (L : ℕ), 1 ≤ L → A - L • B + (B - A + (L - 1) • B) = 0 := by
    intro A B L hL
    obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
    rw [Nat.add_sub_cancel, succ_nsmul]
    abel
  have e : gg Y V.l - (V.l : C) • Y.h + (Y.h - gg Y V.l + (V.l - 1) • Y.h) = 0 := by
    rw [Nat.cast_smul_eq_nsmul C]
    exact key _ _ _ hl
  rw [e, ex_zero]
end Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
