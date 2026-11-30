-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KMajSum.summable_bump
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:12:16.446797+00:00
-- url     : https://prove2.me/submissions/24976bd1-379c-4066-b4f9-192f12e6b822

import Mathlib
import Definitions.hex_09.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableLatticeHeightSeries
import Theorems.hex_6b.hex_38.Thm_GlobalTheory_CompanionTheory_KMajSum_place_nonneg
import Theorems.hex_59.hex_1d.Thm_GlobalTheory_CompanionTheory_KMajSum_summable_integers
import Theorems.hex_bb.hex_55.Thm_GlobalTheory_CompanionTheory_KMajSum_bump_nonneg
import Theorems.hex_8e.hex_e4.Thm_GlobalTheory_CompanionTheory_KMajSum_place_div_natCast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Filter Topology
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KMajSum
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.KMajSum
theorem _root_.solution (h2 : Module.finrank ℚ K = 2) (hc : IsTotallyComplex K)
    (w : InfinitePlace K) {M : ℕ} (hM : 0 < M) : Summable (bump w M) := by
  have hM0 : (M : K) ≠ 0 := by exact_mod_cast hM.ne'
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  let g : 𝓞 K → K := fun a => (a : K) / M
  have hg : Function.Injective g := by
    intro a b hab
    exact RingOfIntegers.coe_injective ((div_left_inj' hM0).1 hab)
  refine (hg.summable_iff ?_).1 ?_
  · intro x hx
    refine if_neg ?_
    rintro ⟨a, ha⟩
    refine hx ⟨a, ?_⟩
    simp only [g]
    rw [ha, mul_div_cancel_left₀ _ hM0]
  · have hS := (summable_integers h2 hc w (s := 5 / 2) (by norm_num)).mul_left
      ((M : ℝ) ^ (5 / 2 : ℝ))
    refine Summable.of_nonneg_of_le (fun a => bump_nonneg w M _) (fun a => ?_) hS
    have hw := place_nonneg w (a : K)
    have hm : ∃ b : 𝓞 K, (b : K) = (M : K) * g a := ⟨a, by simp only [g]; field_simp⟩
    simp only [Function.comp, bump]
    rw [if_pos hm]
    simp only [g]
    rw [place_div_natCast]
    set t := w (a : K)
    have hM1 : (0 : ℝ) < M := by linarith
    have hP : 0 < 1 + t / M := by positivity
    have hQ : 0 < 1 + t := by linarith
    have hle : 1 + t ≤ M * (1 + t / M) := by
      have : (M : ℝ) * (1 + t / M) = M + t := by field_simp
      rw [this]; linarith
    have hpow : (1 + t) ^ (5 / 2 : ℝ) ≤ (M : ℝ) ^ (5 / 2 : ℝ) * (1 + t / M) ^ (5 / 2 : ℝ) := by
      rw [← Real.mul_rpow hM1.le hP.le]
      exact Real.rpow_le_rpow hQ.le hle (by norm_num)
    have hA : 0 < (1 + t / M) ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hP _
    have hB : 0 < (1 + t) ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hQ _
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hA hB]
    linarith
end GlobalTheory.CompanionTheory.KMajSum
