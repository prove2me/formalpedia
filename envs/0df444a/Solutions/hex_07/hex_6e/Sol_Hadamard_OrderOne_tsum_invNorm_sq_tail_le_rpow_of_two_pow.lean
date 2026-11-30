-- Prove2me | solution 1 for Hadamard.OrderOne.tsum_invNorm_sq_tail_le_rpow_of_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:12:57.186896+00:00
-- url     : https://prove2.me/submissions/8cf5d7b4-150b-4ffb-8034-736a28420dad

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Definitions.hex_d6.hex_2d.Def_Hadamard_OrderOne_CofiniteControl
import Definitions.hex_b3.hex_9b.Def_Hadamard_OrderOne_ZeroCountingBounds
import Definitions.hex_c3.hex_7d.Def_Hadamard_OrderOne_TailEstimates
import Theorems.hex_38.hex_38.Thm_Hadamard_OrderOne_mem_zerosBallFinset_iff
import Theorems.hex_83.hex_ee.Thm_Hadamard_OrderOne_card_zerosBallFinset
import Theorems.hex_9b.hex_16.Thm_Hadamard_OrderOne_ncard_zeros_le_rpow
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero


attribute [local simp] Hadamard.OrderOne.mem_zerosBallFinset_iff
attribute [local simp] Hadamard.OrderOne.card_zerosBallFinset
section
open scoped BigOperators
set_option linter.style.longFile 1700
namespace Hadamard
namespace OrderOne
open Real
private lemma cofinal_zerosBallFinset
    {f : ℂ → ℂ} (Z : ZeroSet f)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0)
    (h_summable : Summable (fun ρ : Z.Zero => (1 : ℝ) / ‖Z.z ρ‖ ^ 2)) :
    ∀ t : Finset Z.Zero, ∃ n : ℕ, t ⊆ zerosBallFinset Z h_z_ne_zero h_summable n := by
  classical
  intro t
  by_cases ht : t = ∅
  · subst ht
    refine ⟨0, by simp⟩
  · have ht_ne : t.Nonempty := Finset.nonempty_iff_ne_empty.2 ht
    let t' : Finset ℝ := t.image (fun ρ : Z.Zero => ‖Z.z ρ‖)
    have ht'_ne : t'.Nonempty := ht_ne.image _
    let Rmax : ℝ := t'.max' ht'_ne
    have hRmax : ∀ ρ : Z.Zero, ρ ∈ t → ‖Z.z ρ‖ ≤ Rmax := by
      intro ρ hρ
      have : ‖Z.z ρ‖ ∈ t' := Finset.mem_image_of_mem _ hρ
      exact Finset.le_max' t' (‖Z.z ρ‖) this
    have hpow : ∃ n : ℕ, Rmax < (2 : ℝ) ^ n := by
      simpa using (pow_unbounded_of_one_lt Rmax (by norm_num : (1 : ℝ) < 2))
    refine ⟨Nat.find hpow, ?_⟩
    intro ρ hρ
    have hρ_le : ‖Z.z ρ‖ ≤ Rmax := hRmax ρ hρ
    have hρ_lt : ‖Z.z ρ‖ < (2 : ℝ) ^ (Nat.find hpow) := lt_of_le_of_lt hρ_le (Nat.find_spec hpow)
    exact (mem_zerosBallFinset_iff Z h_z_ne_zero h_summable _ ρ).2 (le_of_lt hρ_lt)
end OrderOne
end Hadamard
end

set_option autoImplicit false
open scoped BigOperators
set_option linter.style.longFile 1700
open Hadamard
open Hadamard.OrderOne
open Real
namespace Hadamard.OrderOne
theorem _root_.solution
    {f : ℂ → ℂ} (hf_entire : Differentiable ℂ f)
    (hf_finite : hasFiniteOrder f) (hf_order_le : order f ≤ 1)
    (Z : ZeroSet f) [Countable Z.Zero]
    (h_zeros_only : ∀ s : ℂ, f s = 0 ↔ ∃ ρ : Z.Zero, s = Z.z ρ)
    (h_inj : Function.Injective Z.z)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0)
    (h_simple : ∀ ρ : Z.Zero, deriv f (Z.z ρ) ≠ 0)
    (h_summable : Summable (fun ρ : Z.Zero => (1 : ℝ) / ‖Z.z ρ‖ ^ 2)) :
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ n₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ n : ℕ, n₀ ≤ n →
          (∑' ρ : ({ρ : Z.Zero | (2 : ℝ) ^ (n + 1) < ‖Z.z ρ‖} : Set Z.Zero),
              (1 : ℝ) / ‖Z.z ρ.val‖ ^ 2)
            ≤ C * ((2 : ℝ) ^ n) ^ (ε - 1) := by
  classical
  intro ε hε0 hε1
  -- Zero-counting bound `N(r) = O(r^(1+ε))`.
  obtain ⟨Rcount, Ccount, hCcount_nonneg, hN_le⟩ :=
    ncard_zeros_le_rpow (f := f) hf_entire hf_finite hf_order_le Z h_zeros_only h_inj h_z_ne_zero
      h_simple ε hε0
  -- Choose `n₀` so that `Rcount ≤ 2^n₀`.
  let R0 : ℝ := max Rcount 1
  have hR0_le : ∃ n₀ : ℕ, R0 ≤ (2 : ℝ) ^ n₀ := by
    have h : ∃ n : ℕ, R0 < (2 : ℝ) ^ n := by
      simpa using (pow_unbounded_of_one_lt R0 (by norm_num : (1 : ℝ) < 2))
    refine ⟨Nat.find h, le_of_lt (Nat.find_spec h)⟩
  obtain ⟨n₀, hn₀⟩ := hR0_le
  have hRcount_le_pow : Rcount ≤ (2 : ℝ) ^ n₀ := le_trans (le_max_left _ _) hn₀
  -- Geometric ratio `q = 2^(ε-1)` with `0 < q < 1` since `ε < 1`.
  let q : ℝ := (2 : ℝ) ^ (ε - 1)
  have hq_pos : 0 < q := by
    simpa [q] using Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (ε - 1)
  have hq_lt_one : q < 1 := by
    have hneg : ε - 1 < 0 := by linarith
    simpa [q] using Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) hneg
  -- Constant controlling the geometric tail.
  let C : ℝ := (2 : ℝ) ^ ((1 : ℝ) + ε) * Ccount * q / (1 - q)
  have hC_nonneg : 0 ≤ C := by
    have hpow_nonneg : 0 ≤ (2 : ℝ) ^ ((1 : ℝ) + ε) :=
      Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
    have hq_nonneg : 0 ≤ q := le_of_lt hq_pos
    have hden_pos : 0 < (1 - q) := sub_pos.mpr hq_lt_one
    have hnum_nonneg : 0 ≤ (2 : ℝ) ^ ((1 : ℝ) + ε) * Ccount * q :=
      mul_nonneg (mul_nonneg hpow_nonneg hCcount_nonneg) hq_nonneg
    exact div_nonneg hnum_nonneg (le_of_lt hden_pos)
  refine ⟨n₀, C, hC_nonneg, ?_⟩
  intro n hn
  -- Work with the indicator function on `Z.Zero`.
  let g : Z.Zero → ℝ := fun ρ =>
    if (2 : ℝ) ^ (n + 1) < ‖Z.z ρ‖ then (1 : ℝ) / ‖Z.z ρ‖ ^ 2 else 0
  have hg_nonneg : ∀ ρ : Z.Zero, 0 ≤ g ρ := by
    intro ρ
    by_cases hρ : (2 : ℝ) ^ (n + 1) < ‖Z.z ρ‖
    · have : 0 ≤ (1 : ℝ) / ‖Z.z ρ‖ ^ 2 := by
        have h1 : 0 ≤ (1 : ℝ) := by norm_num
        have hden : 0 ≤ ‖Z.z ρ‖ ^ 2 := sq_nonneg _
        exact div_nonneg h1 hden
      simp [g, hρ]
    · simp [g, hρ]
  -- Bound dyadic-ball partial sums.
  have hball :
      ∀ m : ℕ,
        (∑ ρ ∈ zerosBallFinset Z h_z_ne_zero h_summable m, g ρ) ≤
          C * ((2 : ℝ) ^ n) ^ (ε - 1) := by
    classical
    intro m
    by_cases hm : m ≤ n + 1
    · have hsum0 :
          (∑ ρ ∈ zerosBallFinset Z h_z_ne_zero h_summable m, g ρ) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro ρ hρ
        have hnorm : ‖Z.z ρ‖ ≤ (2 : ℝ) ^ m :=
          (mem_zerosBallFinset_iff Z h_z_ne_zero h_summable m ρ).1 hρ
        have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (n + 1) :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm
        have : ¬ (2 : ℝ) ^ (n + 1) < ‖Z.z ρ‖ := not_lt_of_ge (le_trans hnorm hpow)
        simp [g, this]
      have hrhs_nonneg : 0 ≤ C * ((2 : ℝ) ^ n) ^ (ε - 1) := by
        have : 0 ≤ ((2 : ℝ) ^ n) ^ (ε - 1) :=
          Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n) _
        exact mul_nonneg hC_nonneg this
      simpa [hsum0] using hrhs_nonneg
    · have hm_ge : n + 1 < m := lt_of_not_ge hm
      let ball : ℕ → Finset Z.Zero := fun t => zerosBallFinset Z h_z_ne_zero h_summable t
      have hsub_ball : ∀ k : ℕ, ball k ⊆ ball (k + 1) := by
        intro k ρ hρ
        have hnorm : ‖Z.z ρ‖ ≤ (2 : ℝ) ^ k :=
          (mem_zerosBallFinset_iff Z h_z_ne_zero h_summable k ρ).1 hρ
        have hk_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ k)
        exact
          (mem_zerosBallFinset_iff Z h_z_ne_zero h_summable (k + 1) ρ).2
            (le_trans hnorm hk_le)
      have hshell :
          ∀ k : ℕ, n + 1 ≤ k →
            (∑ ρ ∈ ball (k + 1) \ ball k, g ρ)
              ≤ (2 : ℝ) ^ ((1 : ℝ) + ε) * Ccount * q ^ k := by
        intro k hk
        let diff : Finset Z.Zero := ball (k + 1) \ ball k
        have hk_pow_le : (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ k :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
        have hdiff_simp :
            (∑ ρ ∈ diff, g ρ) = ∑ ρ ∈ diff, (1 : ℝ) / ‖Z.z ρ‖ ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro ρ hρ
          have hnot : ¬ ‖Z.z ρ‖ ≤ (2 : ℝ) ^ k := by
            intro hle
            have : ρ ∈ ball k :=
              (mem_zerosBallFinset_iff Z h_z_ne_zero h_summable k ρ).2 hle
            exact (Finset.mem_sdiff.1 hρ).2 this
          have hlt : (2 : ℝ) ^ k < ‖Z.z ρ‖ := lt_of_not_ge hnot
          have hcond : (2 : ℝ) ^ (n + 1) < ‖Z.z ρ‖ :=
            lt_of_lt_of_le (hk_pow_le.trans_lt hlt) (le_rfl)
          simp [g, hcond]
        have hterm_le :
            ∀ ρ, ρ ∈ diff → (1 : ℝ) / ‖Z.z ρ‖ ^ 2 ≤ (1 : ℝ) / ((2 : ℝ) ^ k) ^ 2 := by
          intro ρ hρ
          have hnot : ¬ ‖Z.z ρ‖ ≤ (2 : ℝ) ^ k := by
            intro hle
            have : ρ ∈ ball k :=
              (mem_zerosBallFinset_iff Z h_z_ne_zero h_summable k ρ).2 hle
            exact (Finset.mem_sdiff.1 hρ).2 this
          have hk_le_norm : (2 : ℝ) ^ k ≤ ‖Z.z ρ‖ := le_of_lt (lt_of_not_ge hnot)
          have hk2_pos : 0 < ((2 : ℝ) ^ k) ^ 2 := by positivity
          have hk2_le : ((2 : ℝ) ^ k) ^ 2 ≤ ‖Z.z ρ‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k) hk_le_norm 2
          simpa [one_div, inv_pow] using (one_div_le_one_div_of_le hk2_pos hk2_le)
        have hsum_le_card :
            (∑ ρ ∈ diff, (1 : ℝ) / ‖Z.z ρ‖ ^ 2)
              ≤ (diff.card : ℝ) * ((1 : ℝ) / ((2 : ℝ) ^ k) ^ 2) := by
          have hsum_le :
              (∑ ρ ∈ diff, (1 : ℝ) / ‖Z.z ρ‖ ^ 2)
                ≤ ∑ ρ ∈ diff, (1 : ℝ) / ((2 : ℝ) ^ k) ^ 2 :=
            Finset.sum_le_sum hterm_le
          calc
            (∑ ρ ∈ diff, (1 : ℝ) / ‖Z.z ρ‖ ^ 2)
                ≤ ∑ ρ ∈ diff, (1 : ℝ) / ((2 : ℝ) ^ k) ^ 2 := hsum_le
            _ = (diff.card : ℝ) * ((1 : ℝ) / ((2 : ℝ) ^ k) ^ 2) := by simp
        have hRcount_le : Rcount ≤ (2 : ℝ) ^ (k + 1) := by
          have hRcount_le_R0 : Rcount ≤ R0 := le_max_left _ _
          have hn0_le_k : n₀ ≤ k := le_trans hn (le_trans (Nat.le_succ n) hk)
          have hn0_le_k1 : n₀ ≤ k + 1 := Nat.le_succ_of_le hn0_le_k
          have hpow : (2 : ℝ) ^ n₀ ≤ (2 : ℝ) ^ (k + 1) :=
            pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn0_le_k1
          exact le_trans (le_trans hRcount_le_R0 hn₀) hpow
        have hcount_ball :
            (({ρ : Z.Zero | ‖Z.z ρ‖ ≤ (2 : ℝ) ^ (k + 1)} : Set Z.Zero).ncard : ℝ)
              ≤ Ccount * ((2 : ℝ) ^ (k + 1)) ^ ((1 : ℝ) + ε) :=
          hN_le ((2 : ℝ) ^ (k + 1)) hRcount_le
        have hcard_ball :
            ((ball (k + 1)).card : ℝ)
              = (({ρ : Z.Zero | ‖Z.z ρ‖ ≤ (2 : ℝ) ^ (k + 1)} : Set Z.Zero).ncard : ℝ) := by
          exact_mod_cast (card_zerosBallFinset Z h_z_ne_zero h_summable (n := k + 1))
        have hdiff_card_le :
            (diff.card : ℝ) ≤ Ccount * ((2 : ℝ) ^ (k + 1)) ^ ((1 : ℝ) + ε) := by
          have hdiff_card_le_ball : (diff.card : ℝ) ≤ ((ball (k + 1)).card : ℝ) := by
            exact_mod_cast (Finset.card_le_card (Finset.sdiff_subset : diff ⊆ ball (k + 1)))
          have hball_le :
              ((ball (k + 1)).card : ℝ) ≤ Ccount * ((2 : ℝ) ^ (k + 1)) ^ ((1 : ℝ) + ε) := by
            simpa [hcard_ball] using hcount_ball
          exact le_trans hdiff_card_le_ball hball_le
        have hqk : q ^ k = ((2 : ℝ) ^ k) ^ (ε - 1) := by
          simpa [q] using
            (Real.rpow_pow_comm (x := (2 : ℝ)) (hx := by positivity) (ε - 1) k)
        have hdiv :
            ((2 : ℝ) ^ k) ^ (ε - 1)
              = ((2 : ℝ) ^ k) ^ ((1 : ℝ) + ε) / ((2 : ℝ) ^ k) ^ (2 : ℕ) := by
          have hk_pos : 0 < (2 : ℝ) ^ k := by positivity
          have hsub : ((1 : ℝ) + ε) - (2 : ℝ) = ε - 1 := by ring
          simpa [hsub, (Real.rpow_natCast ((2 : ℝ) ^ k) 2)] using
            (Real.rpow_sub hk_pos ((1 : ℝ) + ε) (2 : ℝ))
        have hrewrite :
            Ccount * ((2 : ℝ) ^ (k + 1)) ^ ((1 : ℝ) + ε) * ((1 : ℝ) / ((2 : ℝ) ^ k) ^ 2)
              = (2 : ℝ) ^ ((1 : ℝ) + ε) * Ccount * q ^ k := by
          have hpow_succ : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := by
            simp [pow_succ]
          have hpowk_nonneg : 0 ≤ (2 : ℝ) ^ k := by positivity
          have h2_nonneg : 0 ≤ (2 : ℝ) := by norm_num
          calc
            Ccount * ((2 : ℝ) ^ (k + 1)) ^ ((1 : ℝ) + ε) * ((1 : ℝ) / ((2 : ℝ) ^ k) ^ 2)
                = Ccount * (((2 : ℝ) ^ k * 2) ^ ((1 : ℝ) + ε)) * ((1 : ℝ) / ((2 : ℝ) ^ k) ^ 2) := by
                      simp [hpow_succ]
            _ = Ccount * (((2 : ℝ) ^ k) ^ ((1 : ℝ) + ε) * (2 : ℝ) ^ ((1 : ℝ) + ε)) *
                    ((1 : ℝ) / ((2 : ℝ) ^ k) ^ 2) := by
                      have hsplit :
                          ((2 : ℝ) ^ k * 2) ^ ((1 : ℝ) + ε)
                            = ((2 : ℝ) ^ k) ^ ((1 : ℝ) + ε) * (2 : ℝ) ^ ((1 : ℝ) + ε) := by
                        simpa using
                          (Real.mul_rpow (x := (2 : ℝ) ^ k) (y := (2 : ℝ)) (z := (1 : ℝ) + ε)
                            hpowk_nonneg h2_nonneg)
                      have hsplit' :
                          ((2 : ℝ) * (2 : ℝ) ^ k) ^ ((1 : ℝ) + ε)
                            = (2 : ℝ) ^ ((1 : ℝ) + ε) * ((2 : ℝ) ^ k) ^ ((1 : ℝ) + ε) := by
                        have h2_nonneg' : 0 ≤ (2 : ℝ) := by norm_num
                        have hpowk_nonneg' : 0 ≤ (2 : ℝ) ^ k := by positivity
                        simpa using
                          (Real.mul_rpow (x := (2 : ℝ)) (y := (2 : ℝ) ^ k) (z := (1 : ℝ) + ε)
                            h2_nonneg' hpowk_nonneg')
                      -- avoid simp-canceling `Ccount`
                      simp [hsplit', mul_assoc, mul_comm,
                        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
            _ = (2 : ℝ) ^ ((1 : ℝ) + ε) * Ccount *
                    (((2 : ℝ) ^ k) ^ ((1 : ℝ) + ε) / ((2 : ℝ) ^ k) ^ (2 : ℕ)) := by
                      -- Rearrange and rewrite `a * (1 / b)` as `a / b`,
                      -- but avoid simp-canceling `Ccount`.
                      simp [div_eq_mul_inv, mul_assoc, mul_comm,
                        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
            _ = (2 : ℝ) ^ ((1 : ℝ) + ε) * Ccount * (((2 : ℝ) ^ k) ^ (ε - 1)) := by
                      -- `x^(ε-1) = x^(1+ε) / x^2`
                      simpa [mul_assoc] using
                        congrArg
                          (fun t => (2 : ℝ) ^ ((1 : ℝ) + ε) * Ccount * t)
                          hdiv.symm
            _ = (2 : ℝ) ^ ((1 : ℝ) + ε) * Ccount * q ^ k := by
                      simp [hqk]
        have hcalc :
            (∑ ρ ∈ diff, g ρ)
              ≤ (2 : ℝ) ^ ((1 : ℝ) + ε) * Ccount * q ^ k := by
          calc
            (∑ ρ ∈ diff, g ρ) = ∑ ρ ∈ diff, (1 : ℝ) / ‖Z.z ρ‖ ^ 2 := hdiff_simp
            _ ≤ (diff.card : ℝ) * ((1 : ℝ) / ((2 : ℝ) ^ k) ^ 2) := hsum_le_card
            _ ≤ (Ccount * ((2 : ℝ) ^ (k + 1)) ^ ((1 : ℝ) + ε)) *
                  ((1 : ℝ) / ((2 : ℝ) ^ k) ^ 2) := by
                    gcongr
            _ = (2 : ℝ) ^ ((1 : ℝ) + ε) * Ccount * q ^ k := by
                    simpa [mul_assoc, mul_left_comm, mul_comm] using hrewrite
        simpa [diff] using hcalc
      let t : ℕ := m - (n + 1)
      have hm_eq : n + 1 + t = m := Nat.add_sub_of_le (Nat.le_of_lt hm_ge)
      have hind :
          ∀ j : ℕ,
            (∑ ρ ∈ ball (n + 1 + j), g ρ) ≤
              (2 : ℝ) ^ ((1 : ℝ) + ε) * Ccount * (∑ i ∈ Finset.range j, q ^ (n + 1 + i)) := by
        intro j
        induction j with
        | zero =>
            have hsum0 : (∑ ρ ∈ ball (n + 1), g ρ) = 0 := by
              refine Finset.sum_eq_zero ?_
              intro ρ hρ
              have hnorm : ‖Z.z ρ‖ ≤ (2 : ℝ) ^ (n + 1) :=
                (mem_zerosBallFinset_iff Z h_z_ne_zero h_summable (n := n + 1) ρ).1 hρ
              have : ¬ (2 : ℝ) ^ (n + 1) < ‖Z.z ρ‖ := not_lt_of_ge hnorm
              simp [g, this]
            -- `∑ i ∈ range 0, _ = 0`
            simp [ball, hsum0]
        | succ j ih =>
            set k : ℕ := n + 1 + j
            have hk : n + 1 ≤ k := Nat.le_add_right _ _
            have hsub : ball k ⊆ ball (k + 1) := hsub_ball k
            have hdecomp :=
              (Finset.sum_sdiff (s₁ := ball k) (s₂ := ball (k + 1)) (f := g) hsub).symm
            have hshell_le :
                (∑ ρ ∈ ball (k + 1) \ ball k, g ρ)
                  ≤ (2 : ℝ) ^ ((1 : ℝ) + ε) * Ccount * q ^ k := hshell k hk
            have hgeom :
                (∑ i ∈ Finset.range (j + 1), q ^ (n + 1 + i))
                  = (∑ i ∈ Finset.range j, q ^ (n + 1 + i)) + q ^ k := by
              -- `k = n+1+j` is the new last term.
              simpa [k, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
                (Finset.sum_range_succ (f := fun i => q ^ (n + 1 + i)) j)
            have ih' : (∑ ρ ∈ ball k, g ρ) ≤
                (2 : ℝ) ^ ((1 : ℝ) + ε) * Ccount * (∑ i ∈ Finset.range j, q ^ (n + 1 + i)) := by
              simpa [k, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih
            calc
              (∑ ρ ∈ ball (k + 1), g ρ)
                  = (∑ ρ ∈ ball (k + 1) \ ball k, g ρ) + (∑ ρ ∈ ball k, g ρ) := by
                        simpa [k, add_assoc, add_comm, add_left_comm] using hdecomp
              _ ≤ (2 : ℝ) ^ ((1 : ℝ) + ε) * Ccount * q ^ k +
                    (2 : ℝ) ^ ((1 : ℝ) + ε) * Ccount * (∑ i ∈ Finset.range j, q ^ (n + 1 + i)) := by
                        gcongr
              _ = (2 : ℝ) ^ ((1 : ℝ) + ε) * Ccount *
                    ((∑ i ∈ Finset.range j, q ^ (n + 1 + i)) + q ^ k) := by
                        -- factor out the common scalar
                        set a : ℝ := (2 : ℝ) ^ ((1 : ℝ) + ε) * Ccount
                        have :
                            a * q ^ k + a * (∑ i ∈ Finset.range j, q ^ (n + 1 + i))
                              = a * ((∑ i ∈ Finset.range j, q ^ (n + 1 + i)) + q ^ k) := by
                          calc
                            a * q ^ k + a * (∑ i ∈ Finset.range j, q ^ (n + 1 + i))
                                = a * (q ^ k + (∑ i ∈ Finset.range j, q ^ (n + 1 + i))) := by
                                      simp [mul_add]
                            _ = a * ((∑ i ∈ Finset.range j, q ^ (n + 1 + i)) + q ^ k) := by
                                      simp [add_comm, add_left_comm]
                        -- unfold `a` and reassociate
                        simpa [a, mul_assoc, mul_left_comm, mul_comm] using this
              _ = (2 : ℝ) ^ ((1 : ℝ) + ε) * Ccount *
                    (∑ i ∈ Finset.range (j + 1), q ^ (n + 1 + i)) := by
                        -- avoid simp-canceling the common factor
                        rw [hgeom.symm]
      have hfinite_le :
          (∑ ρ ∈ ball m, g ρ)
            ≤ (2 : ℝ) ^ ((1 : ℝ) + ε) * Ccount *
                (∑ i ∈ Finset.range t, q ^ (n + 1 + i)) := by
        simpa [hm_eq, ball] using hind t
      have hgeom_le :
          (∑ i ∈ Finset.range t, q ^ (n + 1 + i))
            ≤ (q ^ (n + 1)) * (1 - q)⁻¹ := by
        have hsum : Summable (fun i : ℕ => q ^ i) :=
          summable_geometric_of_lt_one (le_of_lt hq_pos) hq_lt_one
        have hsum' : Summable (fun i : ℕ => q ^ (n + 1) * q ^ i) :=
          hsum.mul_left (q ^ (n + 1))
        have hnonneg : ∀ i : ℕ, 0 ≤ q ^ (n + 1) * q ^ i := by
          intro i
          positivity
        have hle_tsum :
            (∑ i ∈ Finset.range t, q ^ (n + 1) * q ^ i) ≤ ∑' i : ℕ, q ^ (n + 1) * q ^ i := by
          refine
            Summable.sum_le_tsum
              (s := Finset.range t) (f := fun i : ℕ => q ^ (n + 1) * q ^ i) ?_ hsum'
          intro i hi
          exact hnonneg i
        have hpow_add : ∀ i : ℕ, q ^ (n + 1 + i) = q ^ (n + 1) * q ^ i := by
          intro i
          simp [pow_add, mul_assoc]
        have hsum_eq :
            (∑ i ∈ Finset.range t, q ^ (n + 1 + i)) =
              (∑ i ∈ Finset.range t, q ^ (n + 1) * q ^ i) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          simp [hpow_add i]
        have htsum_eq :
            (∑' i : ℕ, q ^ (n + 1) * q ^ i) = (q ^ (n + 1)) * (1 - q)⁻¹ := by
          have hgeom0 : (∑' i : ℕ, q ^ i) = (1 - q)⁻¹ :=
            tsum_geometric_of_lt_one (h₁ := le_of_lt hq_pos) (h₂ := hq_lt_one)
          simp [tsum_mul_left, hgeom0]
        have : (∑ i ∈ Finset.range t, q ^ (n + 1 + i))
            ≤ (q ^ (n + 1)) * (1 - q)⁻¹ := by
          exact le_trans (by simpa [hsum_eq] using hle_tsum) (by simp [htsum_eq])
        exact this
      have hq_pow_comm : q ^ n = ((2 : ℝ) ^ n) ^ (ε - 1) := by
        simpa [q] using
          (Real.rpow_pow_comm (x := (2 : ℝ)) (hx := by positivity) (ε - 1) n)
      have hgeom_shift : q ^ (n + 1) = q * ((2 : ℝ) ^ n) ^ (ε - 1) := by
        calc
          q ^ (n + 1) = q ^ n * q := by simp [pow_succ]
          _ = ((2 : ℝ) ^ n) ^ (ε - 1) * q := by simp [hq_pow_comm]
          _ = q * ((2 : ℝ) ^ n) ^ (ε - 1) := by simp [mul_comm]
      have hconst :
          (2 : ℝ) ^ ((1 : ℝ) + ε) * Ccount * ((q ^ (n + 1)) * (1 - q)⁻¹)
            = C * ((2 : ℝ) ^ n) ^ (ε - 1) := by
        simp [C, hgeom_shift, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv]
      calc
        (∑ ρ ∈ ball m, g ρ)
            ≤ (2 : ℝ) ^ ((1 : ℝ) + ε) * Ccount *
                (∑ i ∈ Finset.range t, q ^ (n + 1 + i)) := hfinite_le
        _ ≤ (2 : ℝ) ^ ((1 : ℝ) + ε) * Ccount * ((q ^ (n + 1)) * (1 - q)⁻¹) := by
              gcongr
        _ = C * ((2 : ℝ) ^ n) ^ (ε - 1) := hconst
  have hfinset :
      ∀ t : Finset Z.Zero,
        (∑ ρ ∈ t, g ρ) ≤ C * ((2 : ℝ) ^ n) ^ (ε - 1) := by
    classical
    intro t
    obtain ⟨m, hm⟩ := cofinal_zerosBallFinset Z h_z_ne_zero h_summable t
    have hle_ball :
        (∑ ρ ∈ t, g ρ) ≤ ∑ ρ ∈ zerosBallFinset Z h_z_ne_zero h_summable m, g ρ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hm ?_
      intro ρ hρ hρnot
      exact hg_nonneg ρ
    exact le_trans hle_ball (hball m)
  have ht_nonneg : 0 ≤ C * ((2 : ℝ) ^ n) ^ (ε - 1) := by
    have : 0 ≤ ((2 : ℝ) ^ n) ^ (ε - 1) :=
      Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n) _
    exact mul_nonneg hC_nonneg this
  have htsum_g :
      (∑' ρ : Z.Zero, g ρ) ≤ C * ((2 : ℝ) ^ n) ^ (ε - 1) :=
    tsum_le_of_sum_le' ht_nonneg hfinset
  have hsub :
      (∑' ρ : ({ρ : Z.Zero | (2 : ℝ) ^ (n + 1) < ‖Z.z ρ‖} : Set Z.Zero),
          (‖Z.z ρ.val‖ ^ 2)⁻¹)
        =
        ∑' ρ : Z.Zero, g ρ := by
    -- rewrite the subtype `tsum` as an indicator `tsum` on `Z.Zero`
    simpa [g, one_div, Set.indicator, Set.mem_ofPred_eq] using
      (tsum_subtype (s := ({ρ : Z.Zero | (2 : ℝ) ^ (n + 1) < ‖Z.z ρ‖} : Set Z.Zero))
        (f := fun ρ : Z.Zero => (‖Z.z ρ‖ ^ 2)⁻¹))
  -- work in the `inv` form, then switch back to `1 / _` by simp
  have htail_inv :
      (∑' ρ : ({ρ : Z.Zero | (2 : ℝ) ^ (n + 1) < ‖Z.z ρ‖} : Set Z.Zero),
          (‖Z.z ρ.val‖ ^ 2)⁻¹)
        ≤ C * ((2 : ℝ) ^ n) ^ (ε - 1) := by
    rw [hsub]
    exact htsum_g
  simpa [one_div] using htail_inv
end Hadamard.OrderOne
