-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence.mms_add_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:20:59.960576+00:00
-- url     : https://prove2.me/submissions/ca6f4af0-9f15-4ed3-a47f-5382e0fabf73

import Definitions.hex_f7.hex_26.Def_Formalism_LocalToGlobal_CharacterGerms_FirstStepSecondHalfCondition
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Theorems.hex_99.hex_ce.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_natCast_of_dvd
import Theorems.hex_58.hex_5b.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mms_sum
import Theorems.hex_70.hex_df.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_mul
import Theorems.hex_f1.hex_09.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_pow
import Theorems.hex_a6.hex_b0.Thm_Formalism_L2_FormalSeriesBounds_mm_mul_ge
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


section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
namespace MaximalIdealCongruence
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval
variable {C : Type} [Field C] {V : VF C}
variable {σ τ : Type}
private theorem mms_mul_natCast_lemma_5 {h : MvPowerSeries σ C} (hh : IntS V h) {n : ℕ} (hn : V.l ∣ n) :
    MMS V (h * (n : MvPowerSeries σ C)) := by
  intro μ
  rw [mul_comm, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  exact mm_mul_ge (mm_natCast_of_dvd hn) (hh μ)
end MaximalIdealCongruence
end Formalism.L2.FormalSeriesBounds
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval
variable {C : Type} [Field C] {V : VF C}
variable {σ τ : Type}
namespace Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence
theorem _root_.solution {f g : MvPowerSeries σ C} (hf : IntS V f) (hg : IntS V g) :
    MMS V ((f + g) ^ V.l - f ^ V.l - g ^ V.l) := by
  obtain ⟨k, hk⟩ : ∃ k, V.l = k + 2 := ⟨V.l - 2, by have := V.l_prime.two_le; omega⟩
  have hdvd : ∀ i ∈ Finset.range (k + 1), V.l ∣ (k + 2).choose (i + 1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [hk]
    exact Nat.Prime.dvd_choose_self (hk ▸ V.l_prime) (Nat.succ_ne_zero i) (by omega)
  have hexp : (f + g) ^ V.l - f ^ V.l - g ^ V.l =
      ∑ i ∈ Finset.range (k + 1),
        f ^ (i + 1) * g ^ (k + 2 - (i + 1)) * ((k + 2).choose (i + 1) : MvPowerSeries σ C) := by
    rw [hk, add_pow, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, mul_one, Nat.choose_self, Nat.choose_zero_right, Nat.cast_one,
      Nat.sub_zero, Nat.sub_self]
    ring
  rw [hexp]
  apply mms_sum
  intro i hi
  exact mms_mul_natCast_lemma_5 (intS_mul (intS_pow hf _) (intS_pow hg _)) (hdvd i hi)
end Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence
