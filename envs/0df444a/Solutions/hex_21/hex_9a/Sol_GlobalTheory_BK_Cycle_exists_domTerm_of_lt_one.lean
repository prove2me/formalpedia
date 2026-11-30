-- Prove2me | solution 1 for GlobalTheory.BK.Cycle.exists_domTerm_of_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:07:47.667502+00:00
-- url     : https://prove2.me/submissions/a9557d99-1570-4a25-8082-943d4fd84eea

import Mathlib
import Definitions.hex_32.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormPowLeNormFactorial
import Definitions.hex_6b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormConstantCoeffEqOneOfEisensteinFrobeniusCycle
import Theorems.hex_05.hex_1c.Thm_GlobalTheory_BK_Cycle_exists_domTerm_of_max

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.Cycle
open PowerSeries GlobalTheory.BK
variable {K : Type} [NormedField K] [IsUltrametricDist K]
omit [IsUltrametricDist K]
namespace GlobalTheory.BK.Cycle
theorem _root_.solution {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) {f : K⟦X⟧}
    (h : ∀ n, ‖coeff n f‖ ≤ 1) {m : ℕ} (hm : coeff m f ≠ 0) : ∃ i c, DomTerm ρ f i c := by
  classical
  have hv : 0 < ‖coeff m f‖ * ρ ^ m := mul_pos (norm_pos_iff.mpr hm) (pow_pos hρ m)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hv hρ1
  have htail : ∀ n, N ≤ n → ‖coeff n f‖ * ρ ^ n < ‖coeff m f‖ * ρ ^ m := fun n hn =>
    calc ‖coeff n f‖ * ρ ^ n ≤ ρ ^ n := mul_le_of_le_one_left (pow_pos hρ n).le (h n)
      _ ≤ ρ ^ N := pow_le_pow_of_le_one hρ.le hρ1.le hn
      _ < ‖coeff m f‖ * ρ ^ m := hN
  have hmN : m ∈ Finset.range N := by
    rw [Finset.mem_range]
    by_contra hmN
    exact lt_irrefl _ (htail m (not_lt.mp hmN))
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_max_image (Finset.range N) (fun n => ‖coeff n f‖ * ρ ^ n) ⟨m, hmN⟩
  have hmk : ‖coeff m f‖ * ρ ^ m ≤ ‖coeff k f‖ * ρ ^ k := hk m hmN
  have hall : ∀ n, ‖coeff n f‖ * ρ ^ n ≤ ‖coeff k f‖ * ρ ^ k := fun n => by
    by_cases hn : n < N
    · exact hk n (Finset.mem_range.mpr hn)
    · exact (htail n (not_lt.mp hn)).le.trans hmk
  obtain ⟨i, hi⟩ := exists_domTerm_of_max (lt_of_lt_of_le hv hmk) hall ⟨k, rfl⟩
  exact ⟨i, _, hi⟩
end GlobalTheory.BK.Cycle
