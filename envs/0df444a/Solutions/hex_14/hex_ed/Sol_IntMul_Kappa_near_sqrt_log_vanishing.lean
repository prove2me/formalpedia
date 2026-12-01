-- Prove2me | solution 1 for IntMul.Kappa.near_sqrt_log_vanishing
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-11-30T23:17:08.545835+00:00
-- url     : https://prove2.me/submissions/33b556e4-ff96-42ac-9cb6-ca7292841a37
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_47.hex_ff.Def_IntMul_MultitapeModel
import Theorems.hex_cd.hex_fc.Thm_IntMul_Kappa_uniform_multiplier_sequence

open Filter

/-- The `1/2 + o(1)` form of the uniform multiplication theorem, derived from
the "one machine for all fixed exponents" construction.  For each `j ≥ 1` the
construction gives a constant `C_j` and a threshold after which the machine
runs in time `C_j n (1 + log n)^(1/2 + 1/(j+2))`.  Absorbing `C_j` into the
exponent gives, eventually, the same bound with constant `1` and exponent
`1/2 + 2/(j+2)`.  Taking the largest admissible `j` at each length produces a
single vanishing excess `δ n = 2/(j(n)+2)`. -/
theorem solution :
    ∃ (M : IntMul.MultitapeTM) (δ : ℕ → ℝ),
      (∀ n : ℕ, 1 ≤ n → ∃ T : ℝ, IntMul.MultipliesAt M n T) ∧
      Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        IntMul.MultipliesAt M n
          ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ ((1 / 2 : ℝ) + δ n))) := by
  obtain ⟨M, hcorr, hseq⟩ := IntMul.Kappa.uniform_multiplier_sequence
  let B : ℕ → ℝ := fun n => 1 + Real.log (n : ℝ)
  have hB_one : ∀ n : ℕ, 1 ≤ B n := by
    intro n
    rcases Nat.eq_zero_or_pos n with hn | hn
    · simp [B, hn]
    · have hlog : 0 ≤ Real.log (n : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hn)
      simp [B]
      linarith
  have hB_pos : ∀ n : ℕ, 0 < B n := fun n => lt_of_lt_of_le zero_lt_one (hB_one n)
  -- Absorb the constant of each fixed exponent into the exponent itself.
  have hseq1 : ∀ j : ℕ, 1 ≤ j → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      IntMul.MultipliesAt M n ((n : ℝ) * B n ^ ((1 / 2 : ℝ) + 2 / (j + 2))) := by
    intro j hj
    obtain ⟨C, _hCpos, hCev⟩ := hseq j hj
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hCev
    have hB_tendsto : Tendsto B atTop atTop := by
      have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) + Real.log (n : ℝ)) atTop atTop :=
        tendsto_atTop_add_const_left atTop (1 : ℝ) hlog
      simpa [B] using h1
    have hpow : Tendsto (fun n : ℕ => B n ^ (1 / (j + 2) : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (j + 2))).comp hB_tendsto
    obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 (hpow.eventually_ge_atTop C)
    refine ⟨max N0 N1, ?_⟩
    intro n hn
    have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : N1 ≤ n := le_trans (le_max_right _ _) hn
    have hbound : IntMul.MultipliesAt M n
        (C * (n : ℝ) * B n ^ ((1 / 2 : ℝ) + 1 / (j + 2))) := by
      simpa [B] using hN0 n hn0
    have hC_le : C ≤ B n ^ (1 / (j + 2) : ℝ) := hN1 n hn1
    have hpow_nonneg : 0 ≤ B n ^ ((1 / 2 : ℝ) + 1 / (j + 2)) :=
      Real.rpow_nonneg (le_of_lt (hB_pos n)) _
    have hmul : C * (n : ℝ) * B n ^ ((1 / 2 : ℝ) + 1 / (j + 2)) ≤
        (n : ℝ) * B n ^ ((1 / 2 : ℝ) + 2 / (j + 2)) := by
      have hnnonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
      have h1 : C * B n ^ ((1 / 2 : ℝ) + 1 / (j + 2)) ≤
          B n ^ (1 / (j + 2) : ℝ) * B n ^ ((1 / 2 : ℝ) + 1 / (j + 2)) :=
        mul_le_mul_of_nonneg_right hC_le hpow_nonneg
      have h2 : B n ^ (1 / (j + 2) : ℝ) * B n ^ ((1 / 2 : ℝ) + 1 / (j + 2)) =
          B n ^ ((1 / 2 : ℝ) + 2 / (j + 2)) := by
        rw [← Real.rpow_add (hB_pos n)]
        congr 1
        ring
      calc C * (n : ℝ) * B n ^ ((1 / 2 : ℝ) + 1 / (j + 2))
          = (n : ℝ) * (C * B n ^ ((1 / 2 : ℝ) + 1 / (j + 2))) := by ring
        _ ≤ (n : ℝ) *
              (B n ^ (1 / (j + 2) : ℝ) * B n ^ ((1 / 2 : ℝ) + 1 / (j + 2))) :=
            mul_le_mul_of_nonneg_left h1 hnnonneg
        _ = (n : ℝ) * B n ^ ((1 / 2 : ℝ) + 2 / (j + 2)) := by rw [h2]
    intro x y hx hy
    obtain ⟨t, ht, hhalt⟩ := hbound x y hx hy
    exact ⟨t, le_trans ht hmul, hhalt⟩
  classical
  let N : ℕ → ℕ := fun j => if hj : 1 ≤ j then Classical.choose (hseq1 j hj) else 0
  have hN : ∀ j : ℕ, 1 ≤ j → ∀ n : ℕ, N j ≤ n →
      IntMul.MultipliesAt M n ((n : ℝ) * B n ^ ((1 / 2 : ℝ) + 2 / (j + 2))) := by
    intro j hj n hn
    have hn' : Classical.choose (hseq1 j hj) ≤ n := by
      simpa [N, dif_pos hj] using hn
    exact (Classical.choose_spec (hseq1 j hj)) n hn'
  let k : ℕ → ℕ := fun n => Nat.findGreatest (fun j => N j ≤ n) n
  let δ : ℕ → ℝ := fun n => 2 / ((k n : ℝ) + 2)
  have hk_tendsto : Tendsto k atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro K
    refine ⟨max K (N K), ?_⟩
    intro n hn
    have hKn : K ≤ n := le_trans (le_max_left K (N K)) hn
    have hNK : N K ≤ n := le_trans (le_max_right K (N K)) hn
    exact Nat.le_findGreatest hKn hNK
  have hδ_tendsto : Tendsto δ atTop (nhds 0) := by
    have hg : Tendsto (fun m : ℕ => (2 : ℝ) / ((m : ℝ) + 2)) atTop (nhds 0) := by
      have hden : Tendsto (fun m : ℕ => (m : ℝ) + 2) atTop atTop := by
        simpa [add_comm] using
          (tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
      exact tendsto_const_nhds.div_atTop hden
    exact hg.comp hk_tendsto
  refine ⟨M, δ, hcorr, hδ_tendsto, ?_⟩
  have hNk : ∀ n : ℕ, N (k n) ≤ n := by
    intro n
    exact Nat.findGreatest_spec (P := fun j => N j ≤ n) (Nat.zero_le n) (by
      simp [N])
  have hk1 : ∀ᶠ n : ℕ in atTop, 1 ≤ k n := hk_tendsto.eventually_ge_atTop 1
  filter_upwards [hk1] with n hk1n
  have hbound := hN (k n) hk1n n (hNk n)
  simpa [B, δ] using hbound
