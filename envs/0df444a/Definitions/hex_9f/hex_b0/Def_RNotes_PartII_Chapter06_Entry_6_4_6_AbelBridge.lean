-- Prove2me | Definitions.hex_9f.hex_b0.Def_RNotes_PartII_Chapter06_Entry_6_4_6_AbelBridge
-- name    : RNotes_PartII_Chapter06_Entry_6_4_6_AbelBridge
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:24:11.670032+00:00
-- url     : https://prove2.me/theorems/9fb03767-cf22-5f2f-8ac5-4ccea16dcc57
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_4_6_AbelBridge
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_4_6_AbelBridge` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 6 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_4_6_AbelBridge of the rnote repository at 10f18208.

import Definitions.hex_6d.hex_0c.Def_RNotes_PartII_Chapter06_Entry_6_4_6_Bridge
import Definitions.hex_96.hex_c0.Def_RNotes_PartII_Chapter06_Entry_6_4_6_BetaKernelLimit

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 6.4.6: the Bailey boundary on constant-plus-summable coefficients

Source: Andrews--Berndt Part II, printed pp.132--133, PDF140--141,
Entry 6.4.6 (6.4.5). The source uses an Abel limit. The existing finite
Bailey boundary has the same value on these coefficients once their constant
limit is subtracted. The finite alternating kernel sum below handles the
constant part; dominated convergence handles the absolutely summable error.
No parameter prefactor or numerator product is cancelled.
-/

namespace RNotes.PartII.Chapter06.Entry_6_4_6_AbelBridge

open RNotes Filter Topology
open scoped BigOperators
open RNotes.PartII.Chapter05.Entry_5_4_3

noncomputable section

private theorem euler_ne_zero (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    Upstream.finiteQPoch q q n ≠ 0 :=
  finiteQPoch_ne_zero_of_norm_lt_one q q hq hq n

private theorem finiteQPoch_neg_one_ne_zero
    (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    Upstream.finiteQPoch (-1) q n ≠ 0 := by
  apply finiteQPoch_ne_zero_of_factors
  intro j
  rw [qPochhammerFactor]
  cases j with
  | zero => norm_num
  | succ j =>
      simp only [neg_mul, one_mul, sub_neg_eq_add]
      intro hzero
      have hpow : q ^ (j + 1) = -1 :=
        eq_neg_of_add_eq_zero_right hzero
      have hnorm := congrArg norm hpow
      rw [norm_pow, norm_neg, norm_one] at hnorm
      have hlt : ‖q‖ ^ (j + 1) < 1 :=
        pow_lt_one₀ (norm_nonneg q) hq (by omega)
      linarith

/-- A finite alternating q-binomial sum. The induction uses only the
one-factor product recurrence, with nonzero Euler denominators on the disk. -/
theorem alternating_product_sum (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    (∑ j ∈ Finset.range (N+1), (-1 : ℂ)^j *
      (Upstream.finiteQPoch (-1) q j / Upstream.finiteQPoch q q j)) =
      (-1 : ℂ)^N * (Upstream.finiteQPoch (-1) q N /
        Upstream.finiteQPoch q q N) * (1+q^N)/2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    rw [Upstream.finiteQPoch_succ, Upstream.finiteQPoch_succ]
    have he := euler_ne_zero q hq N
    have hf : 1-q*q^N ≠ 0 := by
      have h := euler_ne_zero q hq (N+1)
      rw [Upstream.finiteQPoch_succ] at h
      exact (mul_ne_zero_iff.mp h).2
    simp only [pow_succ, neg_one_mul, sub_neg_eq_add]
    have hf' : 1-q^N*q ≠ 0 := by simpa [mul_comm] using hf
    field_simp [he, hf, hf']
    ring

/-- The Bailey beta kernel assigns the constant alternating sequence the
finite value `(1+q^N)/2`. This exact identity, rather than pointwise kernel
convergence, is what determines the value of the nonsummable constant part. -/
theorem betaBoundaryKernel_alternating_sum (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    (∑ k ∈ Finset.range (N+1),
      betaBoundaryKernel q N k * (-1 : ℂ)^k) = (1+q^N)/2 := by
  rw [← Finset.sum_range_reflect
    (fun k => betaBoundaryKernel q N k * (-1 : ℂ)^k) (N+1)]
  have hterm : ∀ j ∈ Finset.range (N+1),
      betaBoundaryKernel q N (N+1-1-j) * (-1 : ℂ)^(N+1-1-j) =
      ((-1 : ℂ)^N * Upstream.finiteQPoch q q N /
        Upstream.finiteQPoch (-1) q N) *
      ((-1 : ℂ)^j * (Upstream.finiteQPoch (-1) q j /
        Upstream.finiteQPoch q q j)) := by
    intro j hj
    have hjN : j ≤ N := by simpa using Finset.mem_range.mp hj
    have hsub : N-(N+1-1-j)=j := by omega
    have hsign : (-1 : ℂ)^(N+1-1-j) = (-1 : ℂ)^N * (-1 : ℂ)^j := by
      have he : N = (N-j)+j := by omega
      conv_rhs => rw [he, pow_add]
      rw [mul_assoc, ← pow_add]
      simp [show j+j=2*j by omega, pow_mul]
    rw [betaBoundaryKernel, hsub, hsign]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, alternating_product_sum q hq N]
  have he := euler_ne_zero q hq N
  have hm := finiteQPoch_neg_one_ne_zero q hq N
  have hs : ((-1 : ℂ)^N)^2 = 1 := by rw [← pow_mul, mul_comm N 2, pow_mul]; norm_num
  field_simp [he, hm]
  linear_combination (1+q^N) * hs

/-- Split a boundary row into its exact constant contribution and a genuine
error row. This is finite algebra and needs no summability assumption. -/
theorem betaBoundary_decomposition (q : ℂ) (hq : ‖q‖ < 1)
    (b : ℕ → ℂ) (c : ℂ) (N : ℕ) :
    (∑ k ∈ Finset.range (N+1), betaBoundaryKernel q N k * (-1 : ℂ)^k * b k) =
      ((1+q^N)/2)*c +
        ∑ k ∈ Finset.range (N+1), betaBoundaryKernel q N k *
          ((-1 : ℂ)^k * (b k-c)) := by
  rw [← betaBoundaryKernel_alternating_sum q hq N, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- The Bailey boundary has the Abel value on a constant plus an absolutely
summable error. The constant part is evaluated by the exact finite alternating
kernel identity; only the summable error uses dominated convergence. -/
theorem betaBoundary_constant_add_summable (q : ℂ) (hq : ‖q‖ < 1)
    (b : ℕ → ℂ) (c : ℂ) (hs : Summable (fun k => b k-c)) :
    Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range (N+1),
        betaBoundaryKernel q N k * (-1 : ℂ)^k * b k)
      atTop (nhds (c/2 + ∑' k : ℕ, (-1 : ℂ)^k * (b k-c))) := by
  have he : Summable (fun k => (-1 : ℂ)^k * (b k-c)) := by
    apply hs.norm.of_norm_bounded
    intro k
    simp [norm_pow]
  have herror := Entry_6_4_6_BetaKernelLimit.summable_weight_limit q hq
    (fun k => (-1 : ℂ)^k*(b k-c)) he
  have hconstant : Tendsto (fun N : ℕ => ((1+q^N)/2)*c)
      atTop (nhds (c/2)) := by
    have h1 : Tendsto (fun _N : ℕ => (1 : ℂ)) atTop (nhds 1) := tendsto_const_nhds
    simpa [div_eq_mul_inv, mul_comm] using ((h1.add
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq)).div_const (2 : ℂ)).mul_const c
  simpa only [betaBoundary_decomposition q hq b c] using hconstant.add herror

end
end RNotes.PartII.Chapter06.Entry_6_4_6_AbelBridge


