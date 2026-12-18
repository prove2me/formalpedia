-- Prove2me | solution 1 for BPQMLDPC.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:36:23.534303+00:00
-- url     : https://prove2.me/submissions/4112d0a4-0085-4ae1-83c1-a06104cc5bef

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining
import Definitions.hex_f7.hex_c2.Def_BPQMLDPC_Channels
import Theorems.hex_c4.hex_1f.Thm_QaryBPQM_lemma_7
import Theorems.hex_10.hex_e3.Thm_QaryBPQM_lemma_8
import Theorems.hex_a6.hex_7e.Thm_QaryBPQM_lemma_9
import Theorems.hex_0c.hex_2e.Thm_QaryBPQM_lemma_19

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open BPQMLDPC
open Finset QaryBPQM Filter
open scoped Kronecker Matrix ComplexOrder Topology ComplexConjugate InnerProductSpace

namespace L10

lemma rou_zero (q : ℕ) [NeZero q] : rou q 0 = 1 := by simp [rou]

lemma char_sum {q : ℕ} [NeZero q] (hq : 2 ≤ q) (i : ZMod q) (hi : i ≠ 0) :
    ∑ j : ZMod q, rou q (-(i * j)) = 0 := by
  let G : Matrix (ZMod q) (ZMod q) ℂ := fun _ b => if b = 0 then 1 else 0
  have hE : ∀ j, eigenList G j = 1 := by
    intro j
    unfold eigenList
    rw [Finset.sum_eq_single 0]
    · simp [G, rou_zero]
    · intro b _ hb; simp [G, hb]
    · simp
  have h := lemma_19 hq G i
  simp only [hE, one_mul] at h
  have h0 : G 0 i = 0 := by simp [G, hi]
  rw [h0] at h
  have hq0 : (1 / (q : ℂ)) ≠ 0 := by
    have : (q : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
    simpa using this
  rcases mul_eq_zero.1 h.symm with h1 | h1
  · exact absurd h1 hq0
  · exact h1

lemma norm_rou (q : ℕ) [NeZero q] (k : ZMod q) : ‖rou q k‖ = 1 := by
  unfold rou
  have : 2 * (Real.pi : ℂ) * Complex.I * ((k.val : ℕ) : ℂ) / (q : ℂ) =
      ((2 * Real.pi * (k.val : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma rou_neg (q : ℕ) [NeZero q] (k : ZMod q) : rou q (-k) = conj (rou q k) := by
  have h1 : rou q (-k) * rou q k = 1 := by
    unfold rou
    rw [← Complex.exp_add]
    by_cases hk : k = 0
    · subst hk; simp
    · rw [ZMod.neg_val, if_neg hk]
      have hlt : k.val < q := ZMod.val_lt k
      have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
      have : 2 * (Real.pi : ℂ) * Complex.I * (((q - k.val : ℕ) : ℕ) : ℂ) / (q : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * ((k.val : ℕ) : ℂ) / (q : ℂ) = 2 * (Real.pi : ℂ) * Complex.I := by
        rw [Nat.cast_sub hlt.le]
        field_simp
        ring
      rw [this, Complex.exp_two_pi_mul_I]
  have h2 : conj (rou q k) * rou q k = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_rou]
    simp
  have hne : rou q k ≠ 0 := by
    intro h; have := norm_rou q k; rw [h, norm_zero] at this; exact zero_ne_one this
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

lemma eigen_real {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] (ψ : ZMod q → EuclideanSpace ℂ ι)
    (hψ : IsSymPSC ψ) (m : ZMod q) :
    conj (eigenList (gram ψ) m) = eigenList (gram ψ) m := by
  unfold eigenList
  rw [map_sum]
  have hg : ∀ j, conj (gram ψ 0 j) = gram ψ 0 (-j) := by
    intro j
    have h1 : conj (gram ψ 0 j) = gram ψ j 0 := by
      simp only [gram]
      exact inner_conj_symm (ψ j) (ψ 0)
    rw [h1, hψ.2 j 0, zero_sub]
  have : ∀ j, conj (gram ψ 0 j * rou q (j * m)) = gram ψ 0 (-j) * rou q (-j * m) := by
    intro j
    rw [map_mul, hg, ← rou_neg, neg_mul]
  simp_rw [this]
  exact Fintype.sum_equiv (Equiv.neg (ZMod q)) _ _ (fun j => by simp)

end L10

/-- arXiv:2609.05857v2, Lemma 10, p. 7: for a symmetric q-ary PSC `W : u ↦ |ψ_u⟩⟨ψ_u|` (unit
states, circulant Gram matrix with first row `[1, g_1, …, g_{q−1}]`), the PGM error `Perr(W)` and
the channel fidelity `F(W)` satisfy `F(W)²/4 ≤ Perr(W) ≤ min((q − 1)F(W), 1 − 1/q)`. -/
theorem solution {q : ℕ} [NeZero q] (hq : q.Prime) {ι : Type} [Fintype ι] [DecidableEq ι]
    (ψ : ZMod q → EuclideanSpace ℂ ι) (hψ : IsSymPSC ψ) :
    chanFid (pureChan ψ) ^ 2 / 4 ≤ pgmErr (pureChan ψ) ∧
      pgmErr (pureChan ψ) ≤ min (((q : ℝ) - 1) * chanFid (pureChan ψ)) (1 - 1 / (q : ℝ)) := by
  have hq2 : 2 ≤ q := hq.two_le
  let lam : ZMod q → ℝ := fun m => (eigenList (gram ψ) m).re
  have hlam : HasEigenList ψ lam := by
    intro m
    have := L10.eigen_real ψ hψ m
    exact Complex.conj_eq_iff_re.1 this
  obtain ⟨hlam0, hlamsum⟩ := ((lemma_7 hq2).2 ψ ψ lam hψ hψ hlam hlam).1
  have hF := (lemma_8 hq2 ψ lam hψ hlam).2
  have hP := lemma_9 hq2 ψ lam hψ hlam
  set S := ∑ u ∈ (Finset.univ.erase (0 : ZMod q)), ‖gram ψ 0 u‖ with hS
  set A := (1 / (q : ℝ)) * ∑ u : ZMod q, Real.sqrt (lam u) with hA
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hq0 : (0 : ℝ) < q := by linarith
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun u _ => norm_nonneg _)
  have hg0 : gram ψ 0 0 = 1 := by
    simp only [gram]
    rw [inner_self_eq_norm_sq_to_K, hψ.1 0]; simp
  -- (1) `|λ_j − 1| ≤ Σ_{u≠0} |g_u|`
  have h1 : ∀ j, |lam j - 1| ≤ S := by
    intro j
    have e : ((lam j : ℝ) : ℂ) - 1 =
        ∑ u ∈ Finset.univ.erase (0 : ZMod q), gram ψ 0 u * rou q (u * j) := by
      rw [hlam j]
      unfold eigenList
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
      rw [hg0, zero_mul, L10.rou_zero, mul_one]; ring
    have h3 : ‖((lam j : ℝ) : ℂ) - 1‖ ≤ S := by
      rw [e]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      apply Finset.sum_congr rfl; intro u _
      rw [norm_mul, L10.norm_rou, mul_one]
    have h4 : ‖((lam j : ℝ) : ℂ) - 1‖ = |lam j - 1| := by
      rw [show ((lam j : ℝ) : ℂ) - 1 = ((lam j - 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
    linarith
  -- (2) inverse Fourier relation for `u ≠ 0`
  have h2 : ∀ u : ZMod q, u ≠ 0 → ‖gram ψ 0 u‖ ≤ (1 / (q : ℝ)) * ∑ j, |lam j - 1| := by
    intro u hu
    have e := lemma_19 hq2 (gram ψ) u
    have hcs := L10.char_sum hq2 u hu
    have e2 : gram ψ 0 u = (1 / (q : ℂ)) * ∑ j, (((lam j - 1 : ℝ)) : ℂ) * rou q (-(u * j)) := by
      rw [e]
      congr 1
      have : ∑ j, (((lam j - 1 : ℝ)) : ℂ) * rou q (-(u * j)) =
          ∑ j, eigenList (gram ψ) j * rou q (-(u * j)) - ∑ j, rou q (-(u * j)) := by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _
        rw [← hlam j]; push_cast; ring
      rw [this, hcs, sub_zero]
    rw [e2, norm_mul]
    have hn : ‖(1 / (q : ℂ))‖ = 1 / (q : ℝ) := by
      rw [norm_div, norm_one, Complex.norm_natCast]
    rw [hn]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl; intro j _
    rw [norm_mul, L10.norm_rou, mul_one, Complex.norm_real, Real.norm_eq_abs]
  -- sums of square roots
  have hsq : ∀ j, Real.sqrt (lam j) ^ 2 = lam j := fun j => Real.sq_sqrt (hlam0 j)
  have hsum_sqrt : ∑ j, Real.sqrt (lam j) = q * A := by rw [hA]; field_simp
  have hcardq : (Finset.univ : Finset (ZMod q)).card = q := by
    rw [Finset.card_univ, ZMod.card]
  have hD1 : ∑ j : ZMod q, (Real.sqrt (lam j) - 1) ^ 2 = 2 * q * (1 - A) := by
    have : ∀ j, (Real.sqrt (lam j) - 1) ^ 2 = lam j - 2 * Real.sqrt (lam j) + 1 := by
      intro j; nlinarith [hsq j]
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hlamsum, hsum_sqrt,
      Finset.sum_const, hcardq, nsmul_eq_mul, mul_one]
    ring
  have hD2 : ∑ j : ZMod q, (Real.sqrt (lam j) + 1) ^ 2 = 2 * q * (1 + A) := by
    have : ∀ j, (Real.sqrt (lam j) + 1) ^ 2 = lam j + 2 * Real.sqrt (lam j) + 1 := by
      intro j; nlinarith [hsq j]
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hlamsum, hsum_sqrt,
      Finset.sum_const, hcardq, nsmul_eq_mul, mul_one]
    ring
  have hsqrt_le : ∀ j, (Real.sqrt (lam j) - 1) ^ 2 ≤ |lam j - 1| := by
    intro j
    have hs0 := Real.sqrt_nonneg (lam j)
    have e : lam j - 1 = (Real.sqrt (lam j) - 1) * (Real.sqrt (lam j) + 1) := by nlinarith [hsq j]
    rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ Real.sqrt (lam j) + 1)]
    have := abs_nonneg (Real.sqrt (lam j) - 1)
    have h5 : |Real.sqrt (lam j) - 1| ≤ Real.sqrt (lam j) + 1 := by
      rw [abs_le]; constructor <;> linarith
    calc (Real.sqrt (lam j) - 1) ^ 2 = |Real.sqrt (lam j) - 1| * |Real.sqrt (lam j) - 1| := by
          rw [abs_mul_abs_self, sq]
      _ ≤ |Real.sqrt (lam j) - 1| * (Real.sqrt (lam j) + 1) :=
          mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hPA : pgmErr (pureChan ψ) = 1 - A ^ 2 := by rw [hP]
  have hFS : chanFid (pureChan ψ) = (1 / ((q : ℝ) - 1)) * S := hF
  have hF0 : 0 ≤ chanFid (pureChan ψ) := by rw [hFS]; positivity
  -- upper bound by `(q − 1) F`
  have hup1 : pgmErr (pureChan ψ) ≤ ((q : ℝ) - 1) * chanFid (pureChan ψ) := by
    rw [hPA, hFS, ← mul_assoc, mul_one_div_cancel hq1.ne', one_mul]
    have hsum1 : ∑ j : ZMod q, |lam j - 1| ≤ q * S := by
      calc ∑ j : ZMod q, |lam j - 1| ≤ ∑ j : ZMod q, S := Finset.sum_le_sum (fun j _ => h1 j)
        _ = q * S := by rw [Finset.sum_const, hcardq, nsmul_eq_mul]
    have h6 : 2 * q * (1 - A) ≤ q * S := by
      rw [← hD1]
      exact (Finset.sum_le_sum (fun j _ => hsqrt_le j)).trans hsum1
    have h7 : 2 * (1 - A) ≤ S := by nlinarith
    nlinarith [sq_nonneg (1 - A)]
  -- upper bound by `1 − 1/q`
  have hup2 : pgmErr (pureChan ψ) ≤ 1 - 1 / (q : ℝ) := by
    rw [hPA]
    have hsq_sum : (∑ j : ZMod q, lam j) ≤ (∑ j : ZMod q, Real.sqrt (lam j)) ^ 2 := by
      rw [sq, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      have hj : lam j = Real.sqrt (lam j) * Real.sqrt (lam j) := (Real.mul_self_sqrt (hlam0 j)).symm
      have h10 := Finset.single_le_sum (f := fun j => Real.sqrt (lam j)) (fun i _ => Real.sqrt_nonneg _)
        (Finset.mem_univ j)
      calc lam j = Real.sqrt (lam j) * Real.sqrt (lam j) := hj
        _ ≤ Real.sqrt (lam j) * ∑ j, Real.sqrt (lam j) :=
            mul_le_mul_of_nonneg_left h10 (Real.sqrt_nonneg _)
    rw [hlamsum, hsum_sqrt] at hsq_sum
    have : 1 / (q : ℝ) ≤ A ^ 2 := by
      rw [div_le_iff₀ hq0]
      nlinarith
    linarith
  -- lower bound
  have hlow : chanFid (pureChan ψ) ^ 2 / 4 ≤ pgmErr (pureChan ψ) := by
    have hcard : ((Finset.univ.erase (0 : ZMod q)).card : ℝ) = (q : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), hcardq]
      have : 1 ≤ q := by omega
      push_cast [Nat.cast_sub this]; ring
    have hS_le : S ≤ ((q : ℝ) - 1) * ((1 / (q : ℝ)) * ∑ j, |lam j - 1|) := by
      calc S ≤ ∑ u ∈ Finset.univ.erase (0 : ZMod q), (1 / (q : ℝ)) * ∑ j, |lam j - 1| :=
            Finset.sum_le_sum (fun u hu => h2 u (Finset.ne_of_mem_erase hu))
        _ = ((q : ℝ) - 1) * ((1 / (q : ℝ)) * ∑ j, |lam j - 1|) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
    have hF_le : chanFid (pureChan ψ) ≤ (1 / (q : ℝ)) * ∑ j, |lam j - 1| := by
      rw [hFS]
      calc (1 / ((q : ℝ) - 1)) * S ≤ (1 / ((q : ℝ) - 1)) * (((q : ℝ) - 1) * ((1 / (q : ℝ)) * ∑ j, |lam j - 1|)) :=
            mul_le_mul_of_nonneg_left hS_le (by positivity)
        _ = (1 / (q : ℝ)) * ∑ j, |lam j - 1| := by field_simp
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => |Real.sqrt (lam j) - 1|)
      (fun j => Real.sqrt (lam j) + 1)
    have hprod : ∀ j, |Real.sqrt (lam j) - 1| * (Real.sqrt (lam j) + 1) = |lam j - 1| := by
      intro j
      have hs0 := Real.sqrt_nonneg (lam j)
      have e : lam j - 1 = (Real.sqrt (lam j) - 1) * (Real.sqrt (lam j) + 1) := by nlinarith [hsq j]
      rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ Real.sqrt (lam j) + 1)]
    simp only [hprod, sq_abs] at hCS
    rw [hD1, hD2] at hCS
    have hX0 : 0 ≤ (1 / (q : ℝ)) * ∑ j, |lam j - 1| := by positivity
    have h8 : chanFid (pureChan ψ) ^ 2 ≤ ((1 / (q : ℝ)) * ∑ j, |lam j - 1|) ^ 2 :=
      pow_le_pow_left₀ hF0 hF_le 2
    have h9 : ((1 / (q : ℝ)) * ∑ j, |lam j - 1|) ^ 2 ≤ 4 * (1 - A ^ 2) := by
      rw [mul_pow]
      have : (1 / (q : ℝ)) ^ 2 * (2 * q * (1 - A) * (2 * q * (1 + A))) = 4 * (1 - A ^ 2) := by
        field_simp; ring
      rw [← this]
      exact mul_le_mul_of_nonneg_left hCS (by positivity)
    rw [hPA]
    linarith
  exact ⟨hlow, le_min hup1 hup2⟩
