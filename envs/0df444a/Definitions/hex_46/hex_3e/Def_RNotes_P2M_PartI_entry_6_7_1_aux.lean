-- Prove2me | Definitions.hex_46.hex_3e.Def_RNotes_P2M_PartI_entry_6_7_1_aux
-- name    : RNotes_P2M_PartI_entry_6_7_1_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T06:31:39.601393+00:00
-- url     : https://prove2.me/theorems/463efdb0-b917-5a64-9504-c348e62d9c22
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_6_7_1_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_6_7_1_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 45 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_6_7_1_aux of the rnote repository at d8d674d3.

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_80.hex_7b.Def_RNotes_PartII_Chapter01_Entry_1_7_3
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliary lemmas for Entry 6.7.1

Convolution identities and the coefficient recurrence for the squared-denominator
series, following `.goedel/route-ahead-slurm.md` section `entry_6_7_1`.
-/
namespace RamanujanLostNotebook.PartI

open RNotes
open Filter
open scoped BigOperators Topology

noncomputable section

/-- Right shift: `(Rs s)_0 = 0`, `(Rs s)_{n+1} = s_n`. -/
def Rs (s : ℕ → ℂ) : ℕ → ℂ := fun n => if n = 0 then 0 else s (n-1)

/-- Multiplication by `q^n`. -/
def Ss (q : ℂ) (s : ℕ → ℂ) : ℕ → ℂ := fun n => q^n * s n

/-- Convolution of two sequences. -/
def conv (f g : ℕ → ℂ) : ℕ → ℂ :=
  fun n => ∑ k ∈ Finset.range (n+1), f k * g (n-k)

theorem conv_Rs_left (f g : ℕ → ℂ) (n : ℕ) :
    conv (Rs f) g n = Rs (conv f g) n := by
  rcases n with _ | n
  · simp [conv, Rs]
  · have h0 : Rs f 0 = 0 := by simp [Rs]
    have hs : ∀ m, Rs f (m + 1) = f m := fun m => by simp [Rs]
    have hR : Rs (conv f g) (n + 1) = conv f g n := by simp [Rs]
    show ∑ k ∈ Finset.range (n + 1 + 1), Rs f k * g (n + 1 - k) = Rs (conv f g) (n + 1)
    rw [Finset.sum_range_succ', h0, zero_mul, add_zero, hR]
    show _ = ∑ k ∈ Finset.range (n + 1), f k * g (n - k)
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hs, Nat.add_sub_add_right]

theorem conv_Rs_right (f g : ℕ → ℂ) (n : ℕ) :
    conv f (Rs g) n = Rs (conv f g) n := by
  rcases n with _ | n
  · simp [conv, Rs]
  · have h0 : Rs g 0 = 0 := by simp [Rs]
    have hs : ∀ m, Rs g (m + 1) = g m := fun m => by simp [Rs]
    have hR : Rs (conv f g) (n + 1) = conv f g n := by simp [Rs]
    show ∑ k ∈ Finset.range (n + 1 + 1), f k * Rs g (n + 1 - k) = Rs (conv f g) (n + 1)
    rw [Finset.sum_range_succ, Nat.sub_self (n + 1), h0, mul_zero, add_zero, hR]
    show _ = ∑ k ∈ Finset.range (n + 1), f k * g (n - k)
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show n + 1 - k = (n - k) + 1 by omega, hs]

theorem conv_Ss (q : ℂ) (f g : ℕ → ℂ) (n : ℕ) :
    conv (Ss q f) (Ss q g) n = Ss q (conv f g) n := by
  simp only [conv, Ss]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := by
    have := Finset.mem_range.mp hk
    omega
  rw [show q^k * f k * (q^(n-k) * g (n-k)) = (q^k * q^(n-k)) * (f k * g (n-k)) by ring]
  rw [← pow_add, Nat.add_sub_of_le hk']

theorem conv_Ss_fun (q : ℂ) (f g : ℕ → ℂ) :
    conv (Ss q f) (Ss q g) = Ss q (conv f g) := by
  funext n
  exact conv_Ss q f g n

/-- `(q;q)_{n+1} = (q;q)_n * (1-q^{n+1})`. -/
private lemma qPoch_succ' (q : ℂ) (n : ℕ) :
    qPoch q q (n+1) = qPoch q q n * (1 - q^(n+1)) := by
  unfold qPoch
  rw [Finset.prod_range_succ]
  congr 1
  ring

/-- The denominator sequence. -/
def e671D (q : ℂ) (n : ℕ) : ℂ := qPoch q q n

/-- The Euler-product coefficient. -/
def e (q : ℂ) (n : ℕ) : ℂ := (-1)^n * q^(n*(n-1)/2) / e671D q n

/-- The squared-denominator coefficient. -/
def g (q : ℂ) (n : ℕ) : ℂ := 1 / (e671D q n)^2

/-- The explicit coefficient of the product. -/
def v (q : ℂ) (n : ℕ) : ℂ := q^(n^2) / (e671D q n)^2

private lemma one_sub_pow_ne_zero (q : ℂ) (hq : ‖q‖ < 1) {n : ℕ} (hn : n ≠ 0) :
    1 - q^n ≠ 0 := by
  intro h
  have h1 : q^n = 1 := (sub_eq_zero.mp h).symm
  have h2 : ‖q^n‖ = 1 := by rw [h1]; simp
  rw [norm_pow] at h2
  have h4 : ‖q‖^n < 1 := pow_lt_one₀ (norm_nonneg q) hq hn
  linarith

private lemma e_rec (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    e q (n+1) * (1 - q^(n+1)) = -q^n * e q n := by
  unfold e e671D
  rw [qPoch_succ']
  have hq' : 1 - q^(n+1) ≠ 0 := one_sub_pow_ne_zero q hq (Nat.succ_ne_zero n)
  have hexp : (n+1)*n/2 = n*(n-1)/2 + n := by
    have h : (n+1)*n = n*(n-1) + 2*n := by
      cases n with
      | zero => simp
      | succ m =>
        have hm : m + 1 - 1 = m := by omega
        rw [hm]
        ring
    omega
  rw [show n+1-1 = n by omega]
  rw [hexp, pow_add]
  field_simp [hq']
  ring

private lemma g_rec (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    g q (n+1) * (1 - q^(n+1))^2 = g q n := by
  unfold g e671D
  rw [qPoch_succ']
  have hq' : 1 - q^(n+1) ≠ 0 := one_sub_pow_ne_zero q hq (Nat.succ_ne_zero n)
  field_simp [hq']

private lemma conv_const_mul_left (c : ℂ) (f g : ℕ → ℂ) (n : ℕ) :
    conv (fun k => c * f k) g n = c * conv f g n := by
  unfold conv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

private lemma conv_const_mul_right (f : ℕ → ℂ) (c : ℂ) (g : ℕ → ℂ) (n : ℕ) :
    conv f (fun k => c * g k) n = c * conv f g n := by
  unfold conv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

private lemma conv_sub_left (f g h : ℕ → ℂ) (n : ℕ) :
    conv (fun k => f k - g k) h n = conv f h n - conv g h n := by
  unfold conv
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  ring

private lemma conv_sub_right (f g h : ℕ → ℂ) (n : ℕ) :
    conv f (fun k => g k - h k) n = conv f g n - conv f h n := by
  unfold conv
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  ring

private lemma conv_const_mul_left_fun (c : ℂ) (f g : ℕ → ℂ) :
    conv (fun k => c * f k) g = fun n => c * conv f g n := by
  funext n
  exact conv_const_mul_left c f g n

private lemma conv_const_mul_right_fun (f : ℕ → ℂ) (c : ℂ) (g : ℕ → ℂ) :
    conv f (fun k => c * g k) = fun n => c * conv f g n := by
  funext n
  exact conv_const_mul_right f c g n

private lemma conv_sub_left_fun (f g h : ℕ → ℂ) :
    conv (fun k => f k - g k) h = fun n => conv f h n - conv g h n := by
  funext n
  exact conv_sub_left f g h n

private lemma conv_sub_right_fun (f g h : ℕ → ℂ) :
    conv f (fun k => g k - h k) = fun n => conv f g n - conv f h n := by
  funext n
  exact conv_sub_right f g h n

private lemma conv_Rs_left_fun (f g : ℕ → ℂ) :
    conv (Rs f) g = Rs (conv f g) := by
  funext n
  exact conv_Rs_left f g n

private lemma conv_Rs_right_fun (f g : ℕ → ℂ) :
    conv f (Rs g) = Rs (conv f g) := by
  funext n
  exact conv_Rs_right f g n

/-- The coefficient sequence of the product. -/
def t (q : ℂ) (n : ℕ) : ℂ := conv (e q) (g q) n

private lemma e_eq (q : ℂ) (hq : ‖q‖ < 1) :
    e q = fun m => Ss q (e q) m - Rs (Ss q (e q)) m := by
  funext m
  rcases m with _ | k
  · simp [e, Ss, Rs, e671D]
  · simp only [Ss, Rs, Nat.succ_ne_zero, if_false]
    rw [show k+1-1 = k by omega]
    have h := e_rec q hq k
    linear_combination h

private lemma g_eq (q : ℂ) (hq : ‖q‖ < 1) :
    (fun m => g q m - Rs (g q) m) =
      fun m => 2 * Ss q (g q) m - Ss q (Ss q (g q)) m := by
  funext m
  rcases m with _ | k
  · simp [g, Ss, Rs, e671D, qPoch]
    ring
  · simp only [Ss, Rs, Nat.succ_ne_zero, if_false]
    rw [show k+1-1 = k by omega]
    have h := g_rec q hq k
    rw [← h]
    ring

private lemma t_eq_fun (q : ℂ) (hq : ‖q‖ < 1) :
    t q = fun n => 2 * Ss q (t q) n -
      (Ss q (Ss q (t q)) n - q * Rs (Ss q (Ss q (t q))) n) := by
  have h1 : t q = conv (Ss q (e q)) (fun m => g q m - Rs (g q) m) := by
    unfold t
    conv_lhs => rw [e_eq q hq]
    rw [conv_sub_left_fun, conv_Rs_left_fun]
    rw [conv_sub_right_fun, conv_Rs_right_fun]
  have h2 : (fun m => g q m - Rs (g q) m) =
      fun m => 2 * Ss q (g q) m - Ss q (Ss q (g q)) m := g_eq q hq
  rw [h2] at h1
  have h3 : conv (Ss q (e q)) (fun m => 2 * Ss q (g q) m - Ss q (Ss q (g q)) m) =
      fun n => 2 * conv (Ss q (e q)) (Ss q (g q)) n -
        conv (Ss q (e q)) (Ss q (Ss q (g q))) n := by
    rw [conv_sub_right_fun]
    funext n
    rw [conv_const_mul_right]
  rw [h3] at h1
  have h4 : conv (Ss q (e q)) (Ss q (g q)) = Ss q (t q) := by
    rw [conv_Ss_fun]
    rfl
  have h5 : conv (Ss q (e q)) (Ss q (Ss q (g q))) =
      fun n => Ss q (Ss q (t q)) n - q * Rs (Ss q (Ss q (t q))) n := by
    have he : Ss q (e q) = fun m => Ss q (Ss q (e q)) m - q * Rs (Ss q (Ss q (e q))) m := by
      funext m
      rcases m with _ | k
      · simp [Ss, Rs, e, e671D]
      · simp only [Ss, Rs, Nat.succ_ne_zero, if_false]
        rw [show k+1-1 = k by omega]
        have hh : e q (k+1) * (1 - q^(k+1)) = -q^k * e q k := e_rec q hq k
        linear_combination (q^(k+1)) * hh
    rw [he, conv_sub_left_fun, conv_const_mul_left_fun, conv_Rs_left_fun]
    have hconv : conv (Ss q (Ss q (e q))) (Ss q (Ss q (g q))) = Ss q (Ss q (t q)) := by
      rw [conv_Ss_fun, conv_Ss_fun]
      rfl
    rw [hconv]
  rw [h4, h5] at h1
  exact h1

private lemma t_eq (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    t q n = 2 * Ss q (t q) n -
      (Ss q (Ss q (t q)) n - q * Rs (Ss q (Ss q (t q))) n) :=
  congr_fun (t_eq_fun q hq) n

private lemma D_ne_zero (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) : e671D q n ≠ 0 := by
  unfold e671D qPoch
  rw [← finiteQPoch_eq_prod_range]
  exact finiteEulerPochhammer_ne_zero q hq n

private lemma t_zero (q : ℂ) (hq : ‖q‖ < 1) : t q 0 = 1 := by
  unfold t conv e g e671D qPoch
  simp

private lemma t_rec (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    (1 - q^(n+1))^2 * t q (n+1) = q^(2*n+1) * t q n := by
  have h := t_eq q hq (n+1)
  simp only [Ss, Rs, Nat.succ_ne_zero, if_false] at h
  rw [show n+1-1 = n by omega] at h
  have hqpow : q^(2*n+1) = q * q^(2*n) := by
    rw [show 2*n+1 = 2*n + 1 by rfl, pow_add, pow_one]
    ring
  rw [hqpow]
  linear_combination h

private lemma v_rec (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    (1 - q^(n+1))^2 * v q (n+1) = q^(2*n+1) * v q n := by
  unfold v e671D
  rw [qPoch_succ']
  have hne : 1 - q^(n+1) ≠ 0 := one_sub_pow_ne_zero q hq (Nat.succ_ne_zero n)
  have hD : qPoch q q n ≠ 0 := by
    unfold qPoch
    rw [← finiteQPoch_eq_prod_range]
    exact finiteEulerPochhammer_ne_zero q hq n
  field_simp [hne, hD]
  rw [show (n+1)^2 = n^2 + (2*n+1) by ring, pow_add]
  ring

private lemma t_eq_v (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) : t q n = v q n := by
  induction n with
  | zero => simpa [v, e671D, qPoch] using t_zero q hq
  | succ n ih =>
    have hrec := t_rec q hq n
    have hvrec := v_rec q hq n
    have hne : 1 - q^(n+1) ≠ 0 := one_sub_pow_ne_zero q hq (Nat.succ_ne_zero n)
    have hsq : (1 - q^(n+1))^2 ≠ 0 := pow_ne_zero 2 hne
    have hmain : (1 - q^(n+1))^2 * t q (n+1) =
        (1 - q^(n+1))^2 * v q (n+1) := by
      rw [hrec, hvrec, ih]
    exact mul_left_cancel₀ hsq hmain

private lemma eulerProductTerm_eq (a q : ℂ) (n : ℕ) :
    RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductTerm q (a*q) n =
      e q n * (a*q)^n := by
  unfold RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductTerm e e671D
  rw [show RNotes.PartII.Chapter01.Entry_1_6_1.backwardTriangular n = n*(n-1)/2 by rfl]
  rw [show RNotes.Upstream.finiteQPoch q q n = qPoch q q n by
    exact (finiteQPoch_eq_prod_range q q n).trans rfl]
  ring

private lemma euler_sum (a q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n, e q n * (a*q)^n) = qPochInf (a*q) q := by
  have h := RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries_eq_product q (a*q) hq
  unfold RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries at h
  rw [show (fun n => RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductTerm q (a*q) n) =
      fun n => e q n * (a*q)^n from funext (eulerProductTerm_eq a q)] at h
  exact h

private lemma D_inv_norm_bound (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, ∀ n : ℕ, ‖(e671D q n)⁻¹‖ ≤ C := by
  obtain ⟨C, hC⟩ := RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
    q q hq (eulerPochhammerInfinity_ne_zero q hq)
  refine ⟨C, fun n => ?_⟩
  unfold e671D qPoch
  rw [← finiteQPoch_eq_prod_range]
  exact hC n

private lemma e_summable_norm (a q : ℂ) (hq : ‖q‖ < 1) (haq : ‖a*q‖ < 1) :
    Summable (fun n => ‖e q n * (a*q)^n‖) := by
  obtain ⟨C, hC⟩ := D_inv_norm_bound q hq
  have hbound : ∀ n, ‖e q n * (a*q)^n‖ ≤ C * ‖a*q‖^n := by
    intro n
    have hqpow : ‖q‖^(n*(n-1)/2) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    have hDinv : ‖(e671D q n)⁻¹‖ ≤ C := hC n
    calc
      ‖e q n * (a*q)^n‖ = (‖q‖^(n*(n-1)/2) * ‖(e671D q n)⁻¹‖) * ‖a*q‖^n := by
        rw [norm_mul, norm_pow]
        have he : ‖e q n‖ = ‖q‖^(n*(n-1)/2) * ‖(e671D q n)⁻¹‖ := by
          unfold e
          rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg,
            norm_one, one_pow, one_mul]
        rw [he]
      _ ≤ 1 * C * ‖a*q‖^n := by
        have h1 : ‖q‖^(n*(n-1)/2) * ‖(e671D q n)⁻¹‖ ≤ 1 * C :=
          mul_le_mul hqpow hDinv (norm_nonneg _) zero_le_one
        exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg _) _)
      _ = C * ‖a*q‖^n := by ring
  have hgeom : Summable (fun n => C * ‖a*q‖^n) :=
    Summable.mul_left C (summable_geometric_of_lt_one (norm_nonneg (a*q)) haq)
  exact Summable.of_norm_bounded hgeom (fun n => by
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact hbound n)

lemma g_summable_norm (a q : ℂ) (hq : ‖q‖ < 1) (haq : ‖a*q‖ < 1) :
    Summable (fun n => ‖g q n * (a*q)^n‖) := by
  obtain ⟨C, hC⟩ := D_inv_norm_bound q hq
  have hCnonneg : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
  have hbound : ∀ n, ‖g q n * (a*q)^n‖ ≤ C^2 * ‖a*q‖^n := by
    intro n
    have hDinv : ‖(e671D q n)⁻¹‖ ≤ C := hC n
    calc
      ‖g q n * (a*q)^n‖ = (‖(e671D q n)⁻¹‖^2) * ‖a*q‖^n := by
        rw [norm_mul, norm_pow]
        have hg : ‖g q n‖ = ‖(e671D q n)⁻¹‖^2 := by
          simp [g, norm_pow, norm_inv]
        rw [hg]
      _ ≤ C^2 * ‖a*q‖^n := by
        have h1 : ‖(e671D q n)⁻¹‖^2 ≤ C^2 :=
          pow_le_pow_left₀ (norm_nonneg _) hDinv 2
        exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg _) _)
  have hgeom : Summable (fun n => C^2 * ‖a*q‖^n) :=
    Summable.mul_left (C^2) (summable_geometric_of_lt_one (norm_nonneg (a*q)) haq)
  exact Summable.of_norm_bounded hgeom (fun n => by
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact hbound n)

lemma v_summable_norm (a q : ℂ) (hq : ‖q‖ < 1) (haq : ‖a*q‖ < 1) :
    Summable (fun n => ‖v q n * (a*q)^n‖) := by
  obtain ⟨C, hC⟩ := D_inv_norm_bound q hq
  have hbound : ∀ n, ‖v q n * (a*q)^n‖ ≤ C^2 * ‖a*q‖^n := by
    intro n
    have hDinv : ‖(e671D q n)⁻¹‖ ≤ C := hC n
    have hqpow : ‖q‖^(n^2) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    calc
      ‖v q n * (a*q)^n‖ = (‖q‖^(n^2) * ‖(e671D q n)⁻¹‖^2) * ‖a*q‖^n := by
        rw [norm_mul, norm_pow]
        have hv : ‖v q n‖ = ‖q‖^(n^2) * ‖(e671D q n)⁻¹‖^2 := by
          unfold v
          rw [div_eq_mul_inv, norm_mul, norm_pow, ← inv_pow, norm_pow]
        rw [hv]
      _ ≤ 1 * C^2 * ‖a*q‖^n := by
        have h1 : ‖q‖^(n^2) * ‖(e671D q n)⁻¹‖^2 ≤ 1 * C^2 := by
          apply mul_le_mul hqpow _ (pow_nonneg (norm_nonneg _) 2) zero_le_one
          exact pow_le_pow_left₀ (norm_nonneg _) hDinv 2
        exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg _) _)
      _ = C^2 * ‖a*q‖^n := by ring
  have hgeom : Summable (fun n => C^2 * ‖a*q‖^n) :=
    Summable.mul_left (C^2) (summable_geometric_of_lt_one (norm_nonneg (a*q)) haq)
  exact Summable.of_norm_bounded hgeom (fun n => by
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact hbound n)

lemma v_mul_pow_eq (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    v q n * (a*q)^n = a^n * q^(n*(n+1)) / qPoch q q n^2 := by
  unfold v e671D
  rw [mul_pow]
  have hD : qPoch q q n ≠ 0 := by
    unfold qPoch
    rw [← finiteQPoch_eq_prod_range]
    exact finiteEulerPochhammer_ne_zero q hq n
  field_simp [hD]
  rw [show q^(n^2) * a^n * q^n = a^n * (q^(n^2) * q^n) by ring]
  rw [← pow_add, show n^2 + n = n*(n+1) by ring]

lemma g_mul_pow_eq (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    g q n * (a*q)^n = a^n * q^n / qPoch q q n^2 := by
  unfold g e671D
  rw [mul_pow]
  have hD : qPoch q q n ≠ 0 := by
    unfold qPoch
    rw [← finiteQPoch_eq_prod_range]
    exact finiteEulerPochhammer_ne_zero q hq n
  field_simp [hD]

private lemma cauchy_coeff (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    (∑ k ∈ Finset.range (n+1),
        (e q k * (a*q)^k) * (g q (n-k) * (a*q)^(n-k))) =
      v q n * (a*q)^n := by
  rw [← t_eq_v q hq n]
  unfold t conv
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := by
    have := Finset.mem_range.mp hk
    omega
  rw [show (e q k * (a*q)^k) * (g q (n-k) * (a*q)^(n-k)) =
      (e q k * g q (n-k)) * ((a*q)^k * (a*q)^(n-k)) by ring]
  rw [show (a*q)^k * (a*q)^(n-k) = (a*q)^n by
    rw [← pow_add, Nat.add_sub_of_le hk']]

lemma main_identity (a q : ℂ) (hq : ‖q‖ < 1) (haq : ‖a*q‖ < 1) :
    qPochInf (a*q) q * (∑' n, g q n * (a*q)^n) =
      ∑' n, a^n * q^(n*(n+1)) / qPoch q q n^2 := by
  have hE_abs : Summable (fun n => ‖e q n * (a*q)^n‖) := e_summable_norm a q hq haq
  have hG_abs : Summable (fun n => ‖g q n * (a*q)^n‖) := g_summable_norm a q hq haq
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hE_abs hG_abs
  rw [euler_sum a q hq] at hcauchy
  rw [hcauchy]
  apply tsum_congr
  intro n
  rw [cauchy_coeff a q hq n]
  exact v_mul_pow_eq a q hq n

end
end RamanujanLostNotebook.PartI


