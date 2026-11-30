-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfConjCharts.coeff_inV_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:59:14.379126+00:00
-- url     : https://prove2.me/submissions/5df3be11-33ff-4652-ad85-272839735bdb

import Definitions.hex_11.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentitySelfConjOfTwo
import Definitions.hex_9d.hex_67.Def_Formalism_SharpRestriction_GrowthBounds_CoeffGaugeSquareLowDegree
import Theorems.hex_37.hex_37.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_coeff_embedFirstVar
import Theorems.hex_a3.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_coeff_embedSecondVar
import Theorems.hex_49.hex_2e.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_ee_one
import Theorems.hex_3d.hex_da.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_ee_zero
import Theorems.hex_fe.hex_14.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_eq_ee
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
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
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.SelfConjCharts
open MvPowerSeries
variable {C : Type} [Field C] {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]
namespace Formalism.L2.FormalSeriesBounds.SelfConjCharts
theorem _root_.solution (n j : ℕ) (P Q : PowerSeries C) :
    coeff (ee n j) (inV 1 P * inV 0 Q) = PowerSeries.coeff j P * PowerSeries.coeff n Q := by
  rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (ee 0 j, ee n 0)]
  · rw [coeff_embedSecondVar, coeff_embedFirstVar, if_pos rfl, if_pos rfl]
  · rintro ⟨p, q⟩ hpq hne
    have e := Finset.HasAntidiagonal.mem_antidiagonal.1 hpq
    have e0 : p 0 + q 0 = n := by
      have := DFunLike.congr_fun e 0
      simpa [ee_zero] using this
    have e1 : p 1 + q 1 = j := by
      have := DFunLike.congr_fun e 1
      simpa [ee_one] using this
    show coeff p (inV 1 P) * coeff q (inV 0 Q) = 0
    rw [eq_ee p, eq_ee q, coeff_embedSecondVar, coeff_embedFirstVar]
    by_cases hp : p 0 = 0
    · by_cases hq : q 1 = 0
      · exfalso
        apply hne
        rw [eq_ee p, eq_ee q, hp, hq]
        have h1 : p 1 = j := by omega
        have h2 : q 0 = n := by omega
        rw [h1, h2]
      · rw [if_neg hq, mul_zero]
    · rw [if_neg hp, zero_mul]
  · intro h
    exfalso
    apply h
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    ext x
    fin_cases x <;> simp [ee]
end Formalism.L2.FormalSeriesBounds.SelfConjCharts
