-- Prove2me | solution 1 for CPDNetworks.Known.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T02:02:34.520322+00:00
-- url     : https://prove2.me/submissions/817e1a46-8c3c-4920-bd81-784f9fcce416

import Mathlib
import Definitions.hex_c9.hex_7b.Def_HighDimProb_RandomMatrices_matrixOpNorm
import Definitions.hex_e0.hex_3f.Def_CPDNetworks_Known_Setting
import Theorems.hex_b7.hex_43.Thm_CPDNetworks_Known_lemma_12
import Theorems.hex_5f.hex_96.Thm_CPDNetworks_Known_lemma_3
import Theorems.hex_22.hex_ce.Thm_CPDNetworks_Known_lemma_4

open scoped Matrix
open HighDimProb.RandomMatrices

namespace AuxT1

lemma opNorm_zero {n : ℕ} : matrixOpNorm (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  unfold matrixOpNorm
  simp

lemma log_bound (n : ℕ) (hn : 2 ≤ n) (a m : ℝ) (hm0 : 0 < m) (hm1 : m < 1) (hma : m ≤ a) :
    Real.log (2 * n / a) ≤ 2 * Real.log (n / m) := by
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < a := lt_of_lt_of_le hm0 hma
  have h1 : Real.log (2 * n / a) ≤ Real.log (2 * n / m) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by positivity) hm0 hma)
  have h2 : Real.log (2 * n / m) = Real.log 2 + Real.log (n / m) := by
    rw [mul_div_assoc, Real.log_mul (by norm_num) (by positivity)]
  have h3 : Real.log 2 ≤ Real.log (n / m) := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hm0]
    nlinarith
  linarith

end AuxT1

open AuxT1 in
open CPDNetworks.Known in
theorem solution :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ Cε C : ℝ, 0 < Cε ∧
      ∀ (n T τ : ℕ) (ω α β R : ℝ), 1 ≤ n → 1 ≤ τ → τ < T → 0 ≤ ω →
        0 < α → α < 1 → 0 < β → β < 1 →
        4 * Real.sqrt 2 * (1 + ε) * Real.sqrt (ω / T) +
            C / Real.sqrt T * Real.log (n / min α β) ≤ R →
        CPDNetworks.Lower.typeI (n := n) (T := T) ω (testKnown τ (thrKnown ε Cε ω α n)) ≤ α ∧
        CPDNetworks.Lower.typeII (n := n) (T := T) {τ} ω R (testKnown τ (thrKnown ε Cε ω α n)) ≤ β := by
  intro ε hε hε2
  obtain ⟨Cε, hCε, hNC⟩ := lemma_12 ε hε hε2
  refine ⟨Cε, 4 * Cε, hCε, ?_⟩
  intro n T τ ω α β R hn hτ1 hτT hω hα0 hα1 hβ0 hβ1 hR
  refine ⟨lemma_3 ε Cε hε hε2 hCε hNC n T τ ω α hn hτ1 hτT hω hα0 hα1, ?_⟩
  have hT : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  set m := min α β with hm
  have hm0 : 0 < m := lt_min hα0 hβ0
  have hm1 : m < 1 := lt_of_le_of_lt (min_le_left α β) hα1
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · -- `n = 1`: the alternative class is empty
    have hn1 : n = 1 := by omega
    subst hn1
    unfold CPDNetworks.Lower.typeII
    apply Real.sSup_le _ hβ0.le
    rintro x ⟨τ', -, Θa, Θb, Pm, hW, -⟩
    exfalso
    obtain ⟨hSa, hSb, hRle⟩ := hW
    have hz : Pm ⊙ (Θa - Θb) = 0 := by
      ext i j
      have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst hi hj
      simp [Matrix.hadamard_apply, hSa.1.2 0, hSb.1.2 0]
    rw [hz, opNorm_zero, mul_zero] at hRle
    have hlog : 0 < Real.log ((1 : ℕ) / m) := by
      apply Real.log_pos
      rw [Nat.cast_one, one_div]
      exact (one_lt_inv₀ hm0).mpr hm1
    have h1 : 0 < 4 * Cε / Real.sqrt T * Real.log ((1 : ℕ) / m) := by positivity
    have h2 : 0 ≤ 4 * Real.sqrt 2 * (1 + ε) * Real.sqrt (ω / T) := by positivity
    linarith
  · apply lemma_4 ε Cε hε hε2 hCε hNC n T τ ω α β R hn hτ1 hτT hω hα0 hα1 hβ0 hβ1
    have hla := log_bound n hn2 α m hm0 hm1 (min_le_left α β)
    have hlb := log_bound n hn2 β m hm0 hm1 (min_le_right α β)
    have : Cε / Real.sqrt T * (Real.log (2 * n / α) + Real.log (2 * n / β)) ≤
        4 * Cε / Real.sqrt T * Real.log (n / m) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hsT.le
      nlinarith
    linarith
