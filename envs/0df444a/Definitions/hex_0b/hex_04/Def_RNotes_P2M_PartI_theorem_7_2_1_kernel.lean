-- Prove2me | Definitions.hex_0b.hex_04.Def_RNotes_P2M_PartI_theorem_7_2_1_kernel
-- name    : RNotes_P2M_PartI_theorem_7_2_1_kernel
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T03:04:17.574162+00:00
-- url     : https://prove2.me/theorems/0b04bb29-10c5-5e8a-b248-f06f9e1ceca7
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_7_2_1_kernel
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_7_2_1_kernel` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 37 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_7_2_1_kernel of the rnote repository at 4d5ddaa8.

import Mathlib
import Definitions.hex_7a.hex_45.Def_RamanujanLostNotebook_PartI_ch07_ch07Character
import Definitions.hex_38.hex_3e.Def_RamanujanLostNotebook_PartI_ch07_ch07Primitive
import Definitions.hex_c3.hex_00.Def_RamanujanLostNotebook_PartI_ch07_ch07Moment
import Definitions.hex_93.hex_52.Def_RNotes_P2M_PartI_theorem_7_2_1_aux

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# The kernel for the odd-character expansion, general k

Helper file (no Prove2Me node header), imported by `theorem_7_2_1_expansion`.
The kernel `K(t) = R(e^{-t})/Φ(e^{-t})` with
`R(z) = Σ_{j=1}^{k-2} (Σ_{r≤j} χ r) z^j` and `Φ(z) = 1 + z + ... + z^{k-1}`.
-/

noncomputable section
open Filter Asymptotics
open scoped BigOperators
namespace RamanujanLostNotebook.PartI
namespace Ch721Kernel

open RamanujanLostNotebook.PartI.Ch721Exp
open RNotes.P2M.PartI.Theorem731 RNotes.P2M.PartI.Lemma731

variable {k : ℕ} {χ : ℕ → ℝ}

/-- The partial character sum `c_j = Σ_{r=1}^j χ(r)`. -/
def ch07C (χ : ℕ → ℝ) (j : ℕ) : ℝ := ∑ r ∈ Finset.Icc 1 j, χ r

/-- The numerator polynomial `R(z) = Σ_{j=1}^{k-2} c_j z^j`. -/
def ch07R (k : ℕ) (χ : ℕ → ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (k - 1), Polynomial.C (ch07C χ j) * Polynomial.X ^ j

/-- The denominator polynomial `Φ(z) = 1 + z + ... + z^{k-1}`. -/
def ch07Phi (k : ℕ) : Polynomial ℝ := ∑ i ∈ Finset.range k, Polynomial.X ^ i

/-- The kernel `K(t) = R(e^{-t}) / Φ(e^{-t})`. -/
def ch07Kernel (k : ℕ) (χ : ℕ → ℝ) (t : ℝ) : ℝ :=
  (ch07R k χ).eval (Real.exp (-t)) / (ch07Phi k).eval (Real.exp (-t))

lemma ch07C_zero (χ : ℕ → ℝ) : ch07C χ 0 = 0 := by
  simp [ch07C]

lemma ch07C_succ (χ : ℕ → ℝ) (j : ℕ) :
    ch07C χ (j + 1) = ch07C χ j + χ (j + 1) := by
  rw [ch07C, ch07C, Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1)]

lemma ch07C_top [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ) :
    ch07C χ (k - 1) = 0 := by
  simpa [ch07C] using ch07_sum_zero hk hprim

lemma ch07C_pred_top [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ) :
    ch07C χ (k - 2) = -χ (k - 1) := by
  have htop := ch07C_top hk hprim
  have hs := ch07C_succ χ (k - 2)
  rw [show k - 2 + 1 = k - 1 by omega] at hs
  linarith

/-- Reindex `Icc 1 (k-1)` as `range (k-1)` shifted by one. -/
lemma sum_Icc_one_eq_sum_range (k : ℕ) (f : ℕ → ℝ) :
    (∑ r ∈ Finset.Icc 1 (k - 1), f r) = ∑ j ∈ Finset.range (k - 1), f (j + 1) := by
  rw [show Finset.Icc 1 (k - 1) = (Finset.range (k - 1)).image (fun j => j + 1) by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega]
  rw [Finset.sum_image]
  intro x hx y hy h
  exact Nat.succ.inj h

lemma ch07R_eval (k : ℕ) (χ : ℕ → ℝ) (q : ℝ) :
    (ch07R k χ).eval q = ∑ j ∈ Finset.range (k - 1), ch07C χ j * q ^ j := by
  simp only [ch07R, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]

lemma ch07Phi_eval (k : ℕ) (q : ℝ) :
    (ch07Phi k).eval q = ∑ i ∈ Finset.range k, q ^ i := by
  simp [ch07Phi]

lemma ch07Phi_mul_one_sub (k : ℕ) (q : ℝ) :
    (1 - q) * (ch07Phi k).eval q = 1 - q ^ k := by
  rw [ch07Phi_eval, ← mul_comm]
  exact geom_sum_mul_neg q k

lemma ch07R_mul_one_sub [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ) (q : ℝ) :
    (1 - q) * (ch07R k χ).eval q =
      ∑ r ∈ Finset.Icc 1 (k - 1), χ r * q ^ r := by
  have hc0 : ch07C χ 0 = 0 := ch07C_zero χ
  have hstep (j : ℕ) : ch07C χ (j + 1) - ch07C χ j = χ (j + 1) := by
    rw [ch07C_succ]; ring
  have hpred := ch07C_pred_top (k := k) (χ := χ) hk hprim
  have hA : (∑ j ∈ Finset.range (k - 1), ch07C χ j * q ^ j) =
      ch07C χ 0 + ∑ j ∈ Finset.range (k - 2), ch07C χ (j + 1) * q ^ (j + 1) := by
    rw [show k - 1 = (k - 2) + 1 by omega, Finset.sum_range_succ']
    ring
  have hB : (∑ j ∈ Finset.range (k - 1), ch07C χ j * q ^ (j + 1)) =
      ∑ j ∈ Finset.range (k - 2), ch07C χ j * q ^ (j + 1) +
        ch07C χ (k - 2) * q ^ (k - 1) := by
    rw [show k - 1 = (k - 2) + 1 by omega, Finset.sum_range_succ]
  have hR : (∑ r ∈ Finset.Icc 1 (k - 1), χ r * q ^ r) =
      ∑ j ∈ Finset.range (k - 2), χ (j + 1) * q ^ (j + 1) + χ (k - 1) * q ^ (k - 1) := by
    rw [sum_Icc_one_eq_sum_range]
    rw [show k - 1 = (k - 2) + 1 by omega, Finset.sum_range_succ]
  rw [ch07R_eval]
  rw [Finset.mul_sum]
  calc
    (∑ j ∈ Finset.range (k - 1), (1 - q) * (ch07C χ j * q ^ j))
        = (∑ j ∈ Finset.range (k - 1), ch07C χ j * q ^ j) -
          ∑ j ∈ Finset.range (k - 1), q * (ch07C χ j * q ^ j) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j hj; ring
    _ = (∑ j ∈ Finset.range (k - 1), ch07C χ j * q ^ j) -
          ∑ j ∈ Finset.range (k - 1), ch07C χ j * q ^ (j + 1) := by
          congr 1
          apply Finset.sum_congr rfl
          intro j hj; ring
    _ = _ := by
          rw [hA, hB, hR, hc0, hpred]
          have hABC : (∑ j ∈ Finset.range (k - 2), ch07C χ (j + 1) * q ^ (j + 1)) -
              (∑ j ∈ Finset.range (k - 2), ch07C χ j * q ^ (j + 1)) =
              ∑ j ∈ Finset.range (k - 2), χ (j + 1) * q ^ (j + 1) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro j hj
            rw [← sub_mul, hstep j]
          rw [show (0 : ℝ) +
              (∑ j ∈ Finset.range (k - 2), ch07C χ (j + 1) * q ^ (j + 1)) -
              ((∑ j ∈ Finset.range (k - 2), ch07C χ j * q ^ (j + 1)) +
                -χ (k - 1) * q ^ (k - 1)) =
              ((∑ j ∈ Finset.range (k - 2), ch07C χ (j + 1) * q ^ (j + 1)) -
                (∑ j ∈ Finset.range (k - 2), ch07C χ j * q ^ (j + 1))) +
                χ (k - 1) * q ^ (k - 1) by ring]
          rw [hABC]

/-- For `t > 0`, the kernel equals the finite residue sum. -/
lemma ch07Kernel_eq_finite [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (t : ℝ) (ht : t ≠ 0) :
    ch07Kernel k χ t =
      ∑ r ∈ Finset.Icc 1 (k - 1),
        χ r * Real.exp (-(r : ℝ) * t) / (1 - Real.exp (-(k : ℝ) * t)) := by
  let q : ℝ := Real.exp (-t)
  have hq0 : 0 < q := Real.exp_pos _
  have hqne1 : q ≠ 1 := by
    dsimp [q]
    rw [Real.exp_eq_one_iff]
    exact neg_ne_zero.mpr ht
  have hqne : (1 - q) ≠ 0 := sub_ne_zero.mpr (Ne.symm hqne1)
  have hkqne : (1 - q ^ k) ≠ 0 := by
    rcases lt_or_gt_of_ne ht with htneg | htpos
    · have hq1 : 1 < q := by
        have : ¬ q < 1 := by
          dsimp [q]; rw [Real.exp_lt_one_iff]; linarith
        exact lt_of_le_of_ne (le_of_not_gt this) (Ne.symm hqne1)
      have : 1 < q ^ k := one_lt_pow₀ (by linarith) (by omega : k ≠ 0)
      linarith
    · have hq1 : q < 1 := by
        dsimp [q]; rw [Real.exp_lt_one_iff]; linarith
      have : q ^ k < 1 := pow_lt_one₀ hq0.le hq1 (by omega : k ≠ 0)
      linarith
  have hR : (ch07R k χ).eval q =
      (∑ r ∈ Finset.Icc 1 (k - 1), χ r * q ^ r) / (1 - q) := by
    have h := ch07R_mul_one_sub hk hprim q
    rw [eq_div_iff hqne]
    rw [mul_comm]
    exact h
  have hPhi : (ch07Phi k).eval q = (1 - q ^ k) / (1 - q) := by
    have h := ch07Phi_mul_one_sub k q
    rw [eq_div_iff hqne]
    rw [mul_comm]
    exact h
  have hqpow (r : ℕ) : q ^ r = Real.exp (-(r : ℝ) * t) := by
    dsimp [q]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hS : (∑ r ∈ Finset.Icc 1 (k - 1), χ r * q ^ r) =
      ∑ r ∈ Finset.Icc 1 (k - 1), χ r * Real.exp (-(r : ℝ) * t) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [hqpow r]
  have halg : ((∑ r ∈ Finset.Icc 1 (k - 1), χ r * q ^ r) / (1 - q)) /
      ((1 - q ^ k) / (1 - q)) =
      (∑ r ∈ Finset.Icc 1 (k - 1), χ r * q ^ r) / (1 - q ^ k) := by
    field_simp [hqne, hkqne]
  unfold ch07Kernel
  rw [hR, hPhi, halg, hS, hqpow k, Finset.sum_div]

/-- The sum of the partial character sums is `-M₁`. -/
lemma ch07C_sum [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ) :
    (∑ j ∈ Finset.range (k - 1), ch07C χ j) = -ch07Moment k χ 1 := by
  have hcomm := Finset.sum_comm' (s := Finset.range (k - 1))
    (t := fun j => Finset.Icc 1 j) (t' := Finset.Icc 1 (k - 1))
    (s' := fun r => Finset.Icc r (k - 2)) (f := fun _ r => χ r) (by
      intro j r
      simp only [Finset.mem_range, Finset.mem_Icc]
      omega)
  have hcard (r : ℕ) : (Finset.Icc r (k - 2)).card = k - 1 - r := by
    rw [Nat.card_Icc]
    omega
  have hinner (r : ℕ) : (∑ j ∈ Finset.Icc r (k - 2), χ r) = (k - 1 - r : ℕ) * χ r := by
    rw [Finset.sum_const, hcard r]
    simp [smul_eq_mul]
  have hcast (r : ℕ) (hr : r ∈ Finset.Icc 1 (k - 1)) :
      ((k - 1 - r : ℕ) : ℝ) = (k : ℝ) - 1 - (r : ℝ) := by
    have hrle : r ≤ k - 1 := (Finset.mem_Icc.mp hr).2
    rw [Nat.cast_sub hrle, Nat.cast_sub (by omega : 1 ≤ k)]
    push_cast
    ring
  change (∑ j ∈ Finset.range (k - 1), ∑ r ∈ Finset.Icc 1 j, χ r) = -ch07Moment k χ 1
  calc
    (∑ j ∈ Finset.range (k - 1), ∑ r ∈ Finset.Icc 1 j, χ r)
        = ∑ r ∈ Finset.Icc 1 (k - 1), (k - 1 - r : ℕ) * χ r := by
          rw [hcomm]
          apply Finset.sum_congr rfl
          intro r hr
          rw [hinner]
    _ = ∑ r ∈ Finset.Icc 1 (k - 1), ((k : ℝ) - 1 - (r : ℝ)) * χ r := by
          apply Finset.sum_congr rfl
          intro r hr
          rw [hcast r hr]
    _ = -ch07Moment k χ 1 := by
          have hsplit : (∑ r ∈ Finset.Icc 1 (k - 1), ((k : ℝ) - 1 - (r : ℝ)) * χ r)
              = ((k : ℝ) - 1) * (∑ r ∈ Finset.Icc 1 (k - 1), χ r) -
                ∑ r ∈ Finset.Icc 1 (k - 1), (r : ℝ) * χ r := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro r hr
            ring
          rw [hsplit, ch07_sum_zero hk hprim]
          simp only [mul_zero, zero_sub]
          rw [ch07Moment]
          apply neg_inj.mpr
          apply Finset.sum_congr rfl
          intro r hr
          ring

/-- `K(0) = -M₁ / k`. -/
lemma ch07Kernel_zero [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ) :
    ch07Kernel k χ 0 = -ch07Moment k χ 1 / (k : ℝ) := by
  have hR := ch07R_eval k χ 1
  have hPhi := ch07Phi_eval k 1
  have hsum := ch07C_sum (k := k) (χ := χ) hk hprim
  have hPhi' : (ch07Phi k).eval 1 = (k : ℝ) := by
    rw [hPhi]
    simp
  have hR' : (ch07R k χ).eval 1 = -ch07Moment k χ 1 := by
    rw [hR]
    simp only [one_pow, mul_one]
    exact hsum
  unfold ch07Kernel
  rw [neg_zero, Real.exp_zero, hR', hPhi']

/-- The kernel is even. -/
lemma ch07Kernel_even [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) (t : ℝ) (ht : t ≠ 0) :
    ch07Kernel k χ (-t) = ch07Kernel k χ t := by
  rw [ch07Kernel_eq_finite hk hprim (-t) (neg_ne_zero.mpr ht),
      ch07Kernel_eq_finite hk hprim t ht]
  have hbij : Finset.Icc 1 (k - 1) = (Finset.Icc 1 (k - 1)).image (fun r => k - r) := by
    ext s
    simp only [Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨k - s, by omega, by omega⟩
    · rintro ⟨r, hr, rfl⟩
      omega
  have hreindex : (∑ r ∈ Finset.Icc 1 (k - 1),
        χ r * Real.exp (-(r : ℝ) * (-t)) / (1 - Real.exp (-(k : ℝ) * (-t)))) =
      ∑ r ∈ Finset.Icc 1 (k - 1),
        χ r * Real.exp (-(r : ℝ) * t) / (1 - Real.exp (-(k : ℝ) * t)) := by
    conv_lhs => rw [hbij]
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro r hr
      have hrk : r < k := by
        have := (Finset.mem_Icc.mp hr).2
        omega
      have hneg := ch07_neg hk hprim hodd (r := r) hrk
      rw [hneg]
      have h1 : Real.exp (-((k - r : ℕ) : ℝ) * (-t)) = Real.exp (((k : ℝ) - (r : ℝ)) * t) := by
        rw [Nat.cast_sub hrk.le]
        congr 1
        ring
      have h2 : Real.exp (-(k : ℝ) * (-t)) = Real.exp ((k : ℝ) * t) := by
        congr 1
        ring
      rw [h1, h2]
      have hkt : (k : ℝ) * t ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) ht
      have hd1 : 1 - Real.exp ((k : ℝ) * t) ≠ 0 := by
        rw [sub_ne_zero, ne_comm, Ne, Real.exp_eq_one_iff]
        exact hkt
      have hd2 : 1 - Real.exp (-(k : ℝ) * t) ≠ 0 := by
        rw [sub_ne_zero, ne_comm, Ne, Real.exp_eq_one_iff, neg_mul]
        exact neg_ne_zero.mpr hkt
      have ea : Real.exp (((k : ℝ) - (r : ℝ)) * t) =
          Real.exp (-(r : ℝ) * t) * Real.exp ((k : ℝ) * t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have eb : Real.exp ((k : ℝ) * t) * Real.exp (-(k : ℝ) * t) = 1 := by
        rw [← Real.exp_add, Real.exp_eq_one_iff]
        ring
      have hexp : Real.exp (((k : ℝ) - (r : ℝ)) * t) * (1 - Real.exp (-(k : ℝ) * t)) =
          -Real.exp (-(r : ℝ) * t) * (1 - Real.exp ((k : ℝ) * t)) := by
        rw [ea]
        linear_combination (-Real.exp (-(r : ℝ) * t)) * eb
      rw [div_eq_div_iff hd1 hd2]
      linear_combination (-χ r) * hexp
    · intro r hr s hs h
      have hr' := Finset.mem_Icc.mp (Finset.mem_coe.mp hr)
      have hs' := Finset.mem_Icc.mp (Finset.mem_coe.mp hs)
      have h' : k - r = k - s := h
      omega
  rw [hreindex]

/-! ## Smoothness and jets of the kernel -/

/-- Polynomial evaluation is smooth. -/
lemma ch07_poly_eval_smooth (P : Polynomial ℝ) :
    ContDiff ℝ ⊤ (fun y : ℝ => P.eval y) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa [Polynomial.eval_add] using hp.add hq
  | monomial n a =>
      simpa [Polynomial.eval_monomial] using (contDiff_const.mul (contDiff_id.pow n))

/-- `Φ(q) > 0` for `q > 0`. -/
lemma ch07Phi_eval_pos (k : ℕ) (hk : 1 ≤ k) {q : ℝ} (hq : 0 < q) :
    0 < (ch07Phi k).eval q := by
  rw [ch07Phi_eval]
  exact Finset.sum_pos (fun i hi => pow_pos hq i) (Finset.nonempty_range_iff.mpr (by omega))

/-- The kernel is smooth. -/
lemma ch07Kernel_smooth (k : ℕ) (hk : 1 ≤ k) : ContDiff ℝ ⊤ (ch07Kernel k χ) := by
  have he : ContDiff ℝ ⊤ (fun t : ℝ => Real.exp (-t)) := by fun_prop
  have hR : ContDiff ℝ ⊤ (fun t : ℝ => (ch07R k χ).eval (Real.exp (-t))) :=
    (ch07_poly_eval_smooth (ch07R k χ)).comp he
  have hD : ContDiff ℝ ⊤ (fun t : ℝ => (ch07Phi k).eval (Real.exp (-t))) :=
    (ch07_poly_eval_smooth (ch07Phi k)).comp he
  unfold ch07Kernel
  exact hR.div hD (fun t => (ch07Phi_eval_pos k hk (Real.exp_pos _)).ne')

/-- The numerator polynomial shifted down by one: `R(X) = X · Rshift(X)`. -/
def ch07Rshift (k : ℕ) (χ : ℕ → ℝ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (k - 2), Polynomial.C (ch07C χ (i + 1)) * Polynomial.X ^ i

/-- `R = X · Rshift`. -/
lemma ch07R_eq_X_mul_shift (k : ℕ) (χ : ℕ → ℝ) :
    ch07R k χ = Polynomial.X * ch07Rshift k χ := by
  unfold ch07R ch07Rshift
  rw [Finset.mul_sum]
  rcases Nat.lt_or_ge k 2 with hk | hk
  · have h1 : k - 1 = 0 := by omega
    have h2 : k - 2 = 0 := by omega
    simp [h1, h2]
  · rw [show k - 1 = (k - 2) + 1 by omega, Finset.sum_range_succ', ch07C_zero,
      Polynomial.C_0, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ring

/-- The jet polynomials of the kernel: `K^{(n)}(t) = e^{-t} P_n(e^{-t}) / Φ(e^{-t})^{n+1}`. -/
def ch07JetPoly (k : ℕ) (χ : ℕ → ℝ) : ℕ → Polynomial ℝ
  | 0 => ch07Rshift k χ
  | n + 1 =>
      -((ch07JetPoly k χ n + Polynomial.X * (ch07JetPoly k χ n).derivative) * ch07Phi k) +
        Polynomial.C ((n + 1 : ℕ) : ℝ) * Polynomial.X * ch07JetPoly k χ n *
          (ch07Phi k).derivative

/-- The iterated derivatives of the kernel, as polynomial expressions. -/
lemma ch07Kernel_jet_poly (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    iteratedDeriv n (ch07Kernel k χ) =
      fun t : ℝ => Real.exp (-t) * (ch07JetPoly k χ n).eval (Real.exp (-t)) /
        ((ch07Phi k).eval (Real.exp (-t))) ^ (n + 1) := by
  induction n with
  | zero =>
    funext t
    rw [iteratedDeriv_zero]
    simp only [ch07Kernel, ch07JetPoly, pow_one]
    rw [ch07R_eq_X_mul_shift]
    simp [Polynomial.eval_mul]
  | succ n ih =>
    change iteratedDeriv (n + 1) (ch07Kernel k χ) = _
    rw [iteratedDeriv_succ, show iteratedDeriv n (ch07Kernel k χ) = _ from ih]
    funext t
    let a := Real.exp (-t)
    let P := ch07JetPoly k χ n
    let D := ch07Phi k
    have hD : 0 < D.eval a :=
      ch07Phi_eval_pos k hk (by dsimp [a]; exact Real.exp_pos _)
    have he : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-a) t := by
      simpa [a, Function.comp_def, mul_neg] using
        (Real.hasDerivAt_exp (-t)).comp t ((hasDerivAt_id t).neg)
    have hp := (P.hasDerivAt a).comp t he
    have hd := (D.hasDerivAt a).comp t he
    have hh := (he.mul hp).div (hd.pow (n + 1)) (pow_ne_zero _ hD.ne')
    have hh' : deriv (fun y : ℝ => Real.exp (-y) * P.eval (Real.exp (-y)) /
        (D.eval (Real.exp (-y))) ^ (n + 1)) t =
        (((-a) * P.eval a + a * (P.derivative.eval a * (-a))) * D.eval a ^ (n + 1) -
          a * P.eval a * (((n + 1 : ℕ) : ℝ) * D.eval a ^ n *
            (D.derivative.eval a * (-a)))) /
          (D.eval a ^ (n + 1)) ^ 2 := by
      convert hh.deriv using 1 <;> rfl
    change deriv (fun y : ℝ => Real.exp (-y) * P.eval (Real.exp (-y)) /
      (D.eval (Real.exp (-y))) ^ (n + 1)) t = _
    rw [hh']
    change _ = a * (ch07JetPoly k χ (n + 1)).eval a / (D.eval a) ^ (n + 2)
    simp only [ch07JetPoly, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C]
    change _ = a * (-((P.eval a + a * P.derivative.eval a) * D.eval a) +
      ((n + 1 : ℕ) : ℝ) * a * P.eval a * D.derivative.eval a) / (D.eval a) ^ (n + 2)
    rw [show n + 2 = (n + 1) + 1 by omega, pow_succ (D.eval a) (n + 1),
      pow_succ (D.eval a) n]
    field_simp [hD.ne', pow_ne_zero n hD.ne'] <;> ring

/-- Uniform exponential bound for the jets. -/
lemma ch07Kernel_jet_bound (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      ‖iteratedDeriv n (ch07Kernel k χ) t‖ ≤ C * Real.exp (-t) := by
  have hp : Continuous (fun y : ℝ => (ch07JetPoly k χ n).eval y) := by fun_prop
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hp.continuousOn
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro t ht
  let a := Real.exp (-t)
  have ha : 0 < a := Real.exp_pos _
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hd : 1 ≤ (ch07Phi k).eval a := by
    rw [ch07Phi_eval]
    have h0 : (0 : ℕ) ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    have hsingle := Finset.single_le_sum (f := fun i : ℕ => a ^ i)
      (fun i hi => pow_nonneg ha.le i) h0
    simpa using hsingle
  have hd' : 1 ≤ ((ch07Phi k).eval a) ^ (n + 1) := by
    simpa only [one_pow] using
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hd (n + 1))
  have hp' : ‖(ch07JetPoly k χ n).eval a‖ ≤ max B 0 :=
    (hB a ⟨ha.le, ha1⟩).trans (le_max_left _ _)
  rw [ch07Kernel_jet_poly k hk n]
  change ‖a * (ch07JetPoly k χ n).eval a / ((ch07Phi k).eval a) ^ (n + 1)‖ ≤ max B 0 * a
  rw [norm_div, norm_mul, Real.norm_eq_abs a, abs_of_pos ha,
    Real.norm_eq_abs (((ch07Phi k).eval a) ^ (n + 1)),
    abs_of_nonneg (zero_le_one.trans hd')]
  calc
    _ ≤ a * ‖(ch07JetPoly k χ n).eval a‖ := div_le_self (by positivity) hd'
    _ ≤ a * max B 0 := mul_le_mul_of_nonneg_left hp' ha.le
    _ = _ := mul_comm _ _

/-- Smoothness of `t ↦ e^{ct}`. -/
lemma ch07_exp_smooth (c : ℝ) (n : ℕ) :
    ContDiff ℝ n (fun t : ℝ => Real.exp (c * t)) := by fun_prop

/-- Iterated derivatives of `t ↦ e^{ct}`. -/
lemma ch07_exp_iteratedDeriv (c : ℝ) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => Real.exp (c * t)) =
      fun t => c ^ n * Real.exp (c * t) := by
  induction n with
  | zero =>
      funext t
      simp
  | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      have he : HasDerivAt (fun y : ℝ => Real.exp (c * y))
          (Real.exp (c * t) * c) t := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_exp (c * t)).comp t ((hasDerivAt_id t).const_mul c)
      calc
        deriv (fun y : ℝ => c ^ n * Real.exp (c * y)) t =
            c ^ n * (Real.exp (c * t) * c) := (he.const_mul (c ^ n)).deriv
        _ = c ^ (n + 1) * Real.exp (c * t) := by rw [pow_succ]; ring

/-- The rescaled kernel `H(u) = K(u/k)`. -/
def ch07H (k : ℕ) (χ : ℕ → ℝ) (t : ℝ) : ℝ :=
  ch07Kernel k χ ((1 / (k : ℝ)) * t)

/-- `H` is smooth. -/
lemma ch07H_smooth [NeZero k] (hk : 3 ≤ k) (n : ℕ) : ContDiff ℝ n (ch07H k χ) := by
  unfold ch07H
  exact (ch07Kernel_smooth k (by omega)).of_le le_top |>.comp
    (by fun_prop : ContDiff ℝ n (fun t : ℝ => (1 / (k : ℝ)) * t))

/-- The fundamental identity `H(u)(e^u - 1) = Σ_r χ(r) e^{(1-r/k)u}`. -/
lemma ch07H_identity [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ) :
    (fun t : ℝ => ch07H k χ t * (Real.exp t - 1)) =
      (fun t : ℝ => ∑ r ∈ Finset.Icc 1 (k - 1),
        χ r * Real.exp (((k : ℝ) - (r : ℝ)) / k * t)) := by
  funext t
  by_cases ht : t = 0
  · subst ht
    simp [ch07H, ch07Kernel_zero hk hprim, ch07_sum_zero hk hprim]
  · have hkt : (1 / (k : ℝ)) * t ≠ 0 := mul_ne_zero (by positivity) ht
    have h1 := ch07Kernel_eq_finite hk hprim ((1 / (k : ℝ)) * t) hkt
    have hexp1 : Real.exp (-(k : ℝ) * ((1 / (k : ℝ)) * t)) = Real.exp (-t) := by
      congr 1; field_simp
    have hexp2 (r : ℕ) : Real.exp (-(r : ℝ) * ((1 / (k : ℝ)) * t)) =
        Real.exp (-(r : ℝ) / k * t) := by
      congr 1; field_simp
    have hratio : (Real.exp t - 1) / (1 - Real.exp (-t)) = Real.exp t := by
      have he : Real.exp (-t) = (Real.exp t)⁻¹ := by rw [Real.exp_neg]
      have hne : Real.exp t - 1 ≠ 0 := by
        rw [sub_ne_zero, Ne, Real.exp_eq_one_iff]; exact ht
      have he0 : Real.exp t ≠ 0 := Real.exp_ne_zero _
      rw [he]
      field_simp [he0, hne]
    unfold ch07H
    rw [h1, hexp1, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r hr
    rw [hexp2 r]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
    calc
      χ r * Real.exp (-(r : ℝ) / k * t) / (1 - Real.exp (-t)) * (Real.exp t - 1)
          = χ r * (Real.exp (-(r : ℝ) / k * t) * ((Real.exp t - 1) /
              (1 - Real.exp (-t)))) := by ring
      _ = χ r * (Real.exp (-(r : ℝ) / k * t) * Real.exp t) := by rw [hratio]
      _ = χ r * Real.exp (((k : ℝ) - (r : ℝ)) / k * t) := by
        congr 1
        rw [← Real.exp_add]
        congr 1
        rw [sub_div, div_self hk0]
        ring

/-- The binomial–Bernoulli identity. -/
lemma ch07Bsum (n : ℕ) (x : ℝ) :
    (∑ j ∈ Finset.range (n + 1), ((n + 1).choose j : ℝ) * bernoulliFun j x) =
      ((n + 1 : ℕ) : ℝ) * x ^ n := by
  have hB (j : ℕ) : Polynomial.aeval x (Polynomial.bernoulli j) = bernoulliFun j x := by
    rw [bernoulliFun, Polynomial.eval_map_algebraMap]
  calc
    _ = ∑ j ∈ Finset.range (n + 1),
        Polynomial.aeval x (((n + 1).choose j : ℚ) • Polynomial.bernoulli j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Algebra.smul_def, ← Polynomial.C_eq_algebraMap, Polynomial.aeval_mul,
        Polynomial.aeval_C, hB j] <;> simp only [map_natCast]
    _ = Polynomial.aeval x (∑ j ∈ Finset.range (n + 1),
        ((n + 1).choose j : ℚ) • Polynomial.bernoulli j) := by
      rw [map_sum]
    _ = _ := by
      rw [Polynomial.sum_bernoulli, Polynomial.aeval_monomial] <;>
        simp only [map_natCast, map_add, map_one, Nat.cast_add, Nat.cast_one]

/-- The coefficient sequence of `H`: `A_n = (Σ_r χ(r) B_{n+1}(1-r/k))/(n+1)`. -/
def ch07A (k : ℕ) (χ : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ r ∈ Finset.Icc 1 (k - 1),
    χ r * bernoulliFun (n + 1) (((k : ℝ) - (r : ℝ)) / k)) / ((n + 1 : ℕ) : ℝ)

/-- The binomial recurrence for `A`: `Σ_j C(n+1,j) A_j = Σ_r χ(r) (1-r/k)^{n+1}`.
The `j = 0` term drops out because `Σ_r χ(r) = 0`. -/
lemma ch07Arec [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), ((n + 1).choose j : ℝ) * ch07A k χ j) =
      ∑ r ∈ Finset.Icc 1 (k - 1), χ r * (((k : ℝ) - (r : ℝ)) / k) ^ (n + 1) := by
  let S : ℕ → ℝ := fun j =>
    ∑ r ∈ Finset.Icc 1 (k - 1), χ r * bernoulliFun j (((k : ℝ) - (r : ℝ)) / k)
  have hS0 : S 0 = 0 := by
    dsimp [S]
    simp only [bernoulliFun_zero, mul_one]
    exact ch07_sum_zero hk hprim
  have hsum : (∑ j ∈ Finset.range (n + 2), ((n + 2).choose j : ℝ) * S j) =
      ((n + 2 : ℕ) : ℝ) *
        (∑ r ∈ Finset.Icc 1 (k - 1), χ r * (((k : ℝ) - (r : ℝ)) / k) ^ (n + 1)) := by
    dsimp [S]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r hr
    have hB : (∑ j ∈ Finset.range (n + 2),
        ((n + 2).choose j : ℝ) * bernoulliFun j (((k : ℝ) - (r : ℝ)) / k)) =
        ((n + 2 : ℕ) : ℝ) * (((k : ℝ) - (r : ℝ)) / k) ^ (n + 1) :=
      ch07Bsum (n + 1) _
    calc (∑ j ∈ Finset.range (n + 2),
            ((n + 2).choose j : ℝ) * (χ r * bernoulliFun j (((k : ℝ) - (r : ℝ)) / k)))
        = χ r * ∑ j ∈ Finset.range (n + 2),
            ((n + 2).choose j : ℝ) * bernoulliFun j (((k : ℝ) - (r : ℝ)) / k) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun j _ => by ring)
      _ = _ := by rw [hB]; ring
  have hsplit : (∑ j ∈ Finset.range (n + 2), ((n + 2).choose j : ℝ) * S j) =
      S 0 + ∑ j ∈ Finset.range (n + 1), ((n + 2).choose (j + 1) : ℝ) * S (j + 1) := by
    rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul]
    exact add_comm _ _
  rw [hsplit, hS0, zero_add] at hsum
  apply mul_left_cancel₀ (show ((n + 2 : ℕ) : ℝ) ≠ 0 by positivity)
  rw [Finset.mul_sum, ← hsum]
  apply Finset.sum_congr rfl
  intro j hj
  have hc : ((n + 2 : ℕ) : ℝ) * ((n + 1).choose j : ℝ) =
      ((n + 2).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (n + 1) j
  rw [← mul_assoc, hc]
  unfold ch07A
  field_simp [show ((j + 1 : ℕ) : ℝ) ≠ 0 by positivity] <;> ring

/-- The Taylor recurrence for `H` at zero. -/
lemma ch07Hrec [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), ((n + 1).choose j : ℝ) * iteratedDeriv j (ch07H k χ) 0) =
      ∑ r ∈ Finset.Icc 1 (k - 1), χ r * (((k : ℝ) - (r : ℝ)) / k) ^ (n + 1) := by
  let E : ℝ → ℝ := fun t => Real.exp t - 1
  have hE (j : ℕ) : ContDiff ℝ j E := by
    have hE' : E = fun t : ℝ => Real.exp (1 * t) - 1 := by
      funext t; simp [E]
    rw [hE']
    exact (ch07_exp_smooth 1 j).sub contDiff_const
  have hdE (j : ℕ) : iteratedDeriv j E 0 = if j = 0 then 0 else 1 := by
    have hE' : E = fun t : ℝ => Real.exp (1 * t) - 1 := by
      funext t; simp [E]
    rw [hE']
    have hc : ContDiff ℝ j (fun _ : ℝ => (1 : ℝ)) := contDiff_const
    rw [iteratedDeriv_fun_sub (ch07_exp_smooth 1 j).contDiffAt hc.contDiffAt,
      ch07_exp_iteratedDeriv 1 j, iteratedDeriv_const]
    by_cases hj : j = 0 <;> simp [hj]
  have hterm : ∀ r ∈ Finset.Icc 1 (k - 1), ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞)
      (fun t : ℝ => χ r * Real.exp (((k : ℝ) - (r : ℝ)) / k * t)) 0 := fun r _ =>
    ((contDiff_const (c := χ r)).mul
      (ch07_exp_smooth (((k : ℝ) - (r : ℝ)) / k) (n + 1))).contDiffAt
  have hh := congrArg (fun f : ℝ → ℝ => iteratedDeriv (n + 1) f 0) (ch07H_identity hk hprim)
  change iteratedDeriv (n + 1) (fun t => ch07H k χ t * E t) 0 =
    iteratedDeriv (n + 1) (fun t : ℝ => ∑ r ∈ Finset.Icc 1 (k - 1),
      χ r * Real.exp (((k : ℝ) - (r : ℝ)) / k * t)) 0 at hh
  rw [iteratedDeriv_fun_mul (ch07H_smooth hk (n + 1)).contDiffAt (hE (n + 1)).contDiffAt,
    iteratedDeriv_fun_sum hterm] at hh
  have hRHS : (∑ r ∈ Finset.Icc 1 (k - 1),
      iteratedDeriv (n + 1) (fun t : ℝ =>
        χ r * Real.exp (((k : ℝ) - (r : ℝ)) / k * t)) 0) =
      ∑ r ∈ Finset.Icc 1 (k - 1), χ r * (((k : ℝ) - (r : ℝ)) / k) ^ (n + 1) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [iteratedDeriv_const_mul_field, ch07_exp_iteratedDeriv]
    simp
  rw [hRHS, Finset.sum_range_succ] at hh
  have hz : iteratedDeriv (n + 1 - (n + 1)) E 0 = 0 := by
    rw [Nat.sub_self, hdE 0, if_pos rfl]
  rw [hz, mul_zero, add_zero] at hh
  simp only [hdE] at hh
  calc
    _ = ∑ j ∈ Finset.range (n + 1), ((n + 1).choose j : ℝ) * iteratedDeriv j (ch07H k χ) 0 *
        (if n + 1 - j = 0 then 0 else 1) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [if_neg (by omega : n + 1 - j ≠ 0), mul_one]
    _ = _ := hh

/-- The jets of `H` at zero are `A_n`. -/
lemma ch07Hjet [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ) (n : ℕ) :
    iteratedDeriv n (ch07H k χ) 0 = ch07A k χ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h1 := ch07Hrec hk hprim n
    have h2 := ch07Arec hk hprim n
    rw [Finset.sum_range_succ, Nat.choose_succ_self_right] at h1 h2
    have he : (∑ j ∈ Finset.range n, ((n + 1).choose j : ℝ) * iteratedDeriv j (ch07H k χ) 0) =
        ∑ j ∈ Finset.range n, ((n + 1).choose j : ℝ) * ch07A k χ j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [ih j (Finset.mem_range.mp hj)]
    rw [he] at h1
    apply mul_left_cancel₀ (show ((n + 1 : ℕ) : ℝ) ≠ 0 by positivity)
    linarith only [h1, h2]

/-- The jets of `K` at zero. -/
lemma ch07Jvalue [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ) (n : ℕ) :
    iteratedDeriv n (ch07Kernel k χ) 0 = (k : ℝ) ^ n * ch07A k χ n := by
  have hkR : (k : ℝ) ≠ 0 := by positivity
  have he : ch07Kernel k χ = fun t : ℝ => ch07H k χ ((k : ℝ) * t) := by
    funext t
    unfold ch07H
    congr 1
    field_simp [hkR]
  change iteratedDeriv n (ch07Kernel k χ) 0 = _
  rw [he, iteratedDeriv_comp_const_mul (ch07H_smooth hk n) (k : ℝ)]
  simp only [mul_zero, ch07Hjet hk hprim n]

/-- The coefficient identity in the form needed by Euler–Maclaurin. -/
lemma ch07Jcoefficient [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) (n : ℕ) (hn : n ≠ 0) :
    -bernoulliFun (2 * n) 0 / ((2 * n).factorial : ℝ) * iteratedDeriv (2 * n) (ch07Kernel k χ) 0 =
      ch07Coefficient k χ (2 * n) * ((2 * n : ℕ) : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hcoeff := coefficient_bernoulli hk hprim hodd n hn1
  have hJ := ch07Jvalue hk hprim (2 * n)
  have hA : ch07A k χ (2 * n) =
      - (∑ r ∈ Finset.Icc 1 (k - 1),
        χ r * bernoulliFun (2 * n + 1) ((r : ℝ) / k)) / ((2 * n + 1 : ℕ) : ℝ) := by
    unfold ch07A
    congr 1
    have hsum : (∑ r ∈ Finset.Icc 1 (k - 1),
        χ r * bernoulliFun (2 * n + 1) (((k : ℝ) - (r : ℝ)) / k)) =
        - ∑ r ∈ Finset.Icc 1 (k - 1),
          χ r * bernoulliFun (2 * n + 1) ((r : ℝ) / k) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      have hrle : r ≤ k := by
        have := (Finset.mem_Icc.mp hr).2
        omega
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
      have hsub : ((k : ℝ) - (r : ℝ)) / k = 1 - (r : ℝ) / k := by
        field_simp [hk0]
      rw [hsub, bernoulliFun_eval_one_sub]
      have hs : (-1 : ℝ) ^ (2 * n + 1) = -1 := by
        rw [pow_succ, pow_mul]
        norm_num
      rw [hs]
      ring
    rw [hsum]
  rw [hcoeff, hJ, hA, bernoulliFun_eval_zero]
  have hd : ((2 * n : ℕ) : ℝ) ≠ 0 := by positivity
  have hd1 : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hf : (((2 * n).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have hfac : ((2 * n + 1).factorial : ℝ) =
      ((2 * n + 1 : ℕ) : ℝ) * ((2 * n).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfac]
  field_simp [hd, hd1, hf]

end Ch721Kernel
end RamanujanLostNotebook.PartI
end


