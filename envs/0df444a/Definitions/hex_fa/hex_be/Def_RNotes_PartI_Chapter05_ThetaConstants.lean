-- Prove2me | Definitions.hex_fa.hex_be.Def_RNotes_PartI_Chapter05_ThetaConstants
-- name    : RNotes_PartI_Chapter05_ThetaConstants
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T22:07:00.820873+00:00
-- url     : https://prove2.me/theorems/fabed47b-b712-5ce6-8801-c70919706168
-- title:
--   Lost Notebook formalization support module PartI.Chapter05.ThetaConstants
-- statement:
--   Support module `RNotes.PartI.Chapter05.ThetaConstants` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 65 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter05.ThetaConstants of the rnote repository at 163a232e.

import Definitions.hex_d8.hex_36.Def_RNotes_PartI_Chapter05_ClassInvariantDefs
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_ed.hex_a9.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_EulerAnalytic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Theta constants on the real nome interval: products, duplication, transformation

Part of the statement split of Entries 5.4.1-5.4.4 (Andrews--Berndt, Lost Notebook I,
Section 5.4; Berndt, Notebooks V, Chapter 34). The nome convention is q = exp(pi i tau).
Real powers have real exponents.

Proof roadmap (statements checked numerically at 40-50 digits, 2026-12-01): ChatGPT answer Q18505,
section 2, in chatgpt-answers/Q18505-1dd3eb22.md. The nonvanishing of convergent products is
`RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one` (Foundation/AnalyticQBinomial.lean).
-/

namespace RNotes.PartI.Chapter05.ThetaConstants

open RNotes
open RNotes.PartI.Chapter05.ClassInvariantDefs
open Filter Topology

/-- Real value of the existing complex infinite q-Pochhammer product. -/
noncomputable def realQPoch (a q : ℝ) : ℝ :=
  (qPochhammerInfinity (a : ℂ) (q : ℂ)).re

/-- Nome at a positive real period ratio r. -/
noncomputable def ratioNome (r : ℝ) : ℝ :=
  Real.exp (-Real.pi * r)

/-- Jacobi theta_2, defined by q^(1/4) f(q^2,1), with a real nome. -/
noncomputable def thetaTwo (q : ℝ) : ℝ :=
  q ^ ((1 : ℝ) / 4) * (ramanujanTheta ((q : ℂ) ^ 2) 1).re

/-- Jacobi theta_3, defined by the bilateral series f(q,q). -/
noncomputable def thetaThree (q : ℝ) : ℝ :=
  (ramanujanTheta (q : ℂ) (q : ℂ)).re

/-- Jacobi theta_4, defined by the bilateral series f(-q,-q). -/
noncomputable def thetaFour (q : ℝ) : ℝ :=
  (ramanujanTheta (-(q : ℂ)) (-(q : ℂ))).re

/-- Modulus constructed from theta constants. -/
noncomputable def thetaModulus (q : ℝ) : ℝ :=
  thetaTwo q ^ 2 / thetaThree q ^ 2

/-- Complementary modulus constructed from theta constants. -/
noncomputable def thetaComplement (q : ℝ) : ℝ :=
  thetaFour q ^ 2 / thetaThree q ^ 2


private lemma theta_abs_sq_lt (q : ℝ) (hq : |q| < 1) :
    |q ^ 2| < 1 := by
  rw [abs_pow]
  exact pow_lt_one₀ (abs_nonneg q) hq (by norm_num)

private lemma theta_partial_cast (a q : ℝ) (n : ℕ) :
    (∏ j ∈ Finset.range n, qPochhammerFactor (a : ℂ) (q : ℂ) j) =
      ((∏ j ∈ Finset.range n, (1 - a * q ^ j) : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [qPochhammerFactor] at ih
      simp only [Finset.prod_range_succ, qPochhammerFactor,
        Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_pow]
      rw [ih]

private lemma theta_partial_limit (a q : ℝ) (hq : |q| < 1) :
    Tendsto (fun n : ℕ => ∏ j ∈ Finset.range n, (1 - a * q ^ j))
      atTop (𝓝 (realQPoch a q)) := by
  have hc : ‖(q : ℂ)‖ < 1 := by simpa using hq
  have h := (qPochhammer_converges (a : ℂ) (q : ℂ) hc).tendsto_prod_nat
  have hr := (Complex.continuous_re.tendsto _).comp h
  simpa only [Function.comp_def, theta_partial_cast, Complex.ofReal_re,
    realQPoch] using hr

/-- Conjugation reality of convergent real-parameter products.
Source context: Andrews--Berndt, Lost Notebook I, Sec. 5.4;
Berndt, Notebooks V, Ch. 34. -/
theorem ofReal_realQPoch (a q : ℝ) (hq : |q| < 1) :
    (realQPoch a q : ℂ) = qPochhammerInfinity (a : ℂ) (q : ℂ) := by
  have hc : ‖(q : ℂ)‖ < 1 := by simpa using hq
  have hprod := (qPochhammer_converges (a : ℂ) (q : ℂ) hc).tendsto_prod_nat
  have hr := (Complex.continuous_ofReal.tendsto (realQPoch a q)).comp
    (theta_partial_limit a q hq)
  have hc' : Tendsto
      (fun n : ℕ => ∏ j ∈ Finset.range n, qPochhammerFactor (a : ℂ) (q : ℂ) j)
      atTop (𝓝 ((realQPoch a q : ℝ) : ℂ)) := by
    simpa only [Function.comp_def, theta_partial_cast] using hr
  exact tendsto_nhds_unique hc' hprod

/-- Strict positivity of a real product whose factors are all positive
and bounded away from a zero infinite-product limit.
Source context: Andrews--Berndt, Lost Notebook I, Sec. 5.4;
Berndt, Notebooks V, Ch. 34. -/
theorem realQPoch_pos (a q : ℝ) (ha : |a| < 1) (hq : |q| < 1) :
    0 < realQPoch a q := by
  have hnonneg : 0 ≤ realQPoch a q := by
    apply ge_of_tendsto' (theta_partial_limit a q hq)
    intro n
    apply Finset.prod_nonneg
    intro j hj
    have hp : a * q ^ j ≤ |a| := by
      calc
        a * q ^ j ≤ |a * q ^ j| := le_abs_self _
        _ = |a| * |q| ^ j := by rw [abs_mul, abs_pow]
        _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left
          (pow_le_one₀ (abs_nonneg q) hq.le) (abs_nonneg a)
        _ = _ := mul_one _
    exact sub_nonneg.mpr (hp.trans ha.le)
  have hne : realQPoch a q ≠ 0 := by
    intro hz
    have hc := qPochhammerInfinity_ne_zero_of_norm_lt_one
      (a : ℂ) (q : ℂ) (by simpa using ha) (by simpa using hq)
    apply hc
    rw [← ofReal_realQPoch a q hq, hz, Complex.ofReal_zero]
  exact lt_of_le_of_ne hnonneg hne.symm

/-- The initial factor 2 in (-1;q)_infinity may be removed.
Source context: Andrews--Berndt, Lost Notebook I, Sec. 5.4;
Berndt, Notebooks V, Ch. 34. -/
theorem qPochhammerInfinity_neg_one_shift (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity (-1) q = 2 * qPochhammerInfinity (-q) q := by
  simpa only [neg_mul, one_mul, sub_neg_eq_add, show (1 : ℂ) + 1 = 2 by norm_num]
    using qPochhammerInfinity_one_step (-1) q hq

/-- (C): (q;-q)_infinity is the reciprocal of (-q;q^2)_infinity.
Source: Andrews--Berndt, Lost Notebook I, Sec. 5.4, product
normalizations (5.4.5), (5.4.11); Berndt, Notebooks V, Ch. 34. -/
theorem alternating_product_mul (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity q (-q) * qPochhammerInfinity (-q) (q ^ 2) = 1 := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq4 : ‖(q ^ 2) ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq2 (by norm_num)
  have he := qPochhammerInfinity_even_odd (q ^ 2) (q ^ 2) hq2
  rw [show q ^ 2 * q ^ 2 = (q ^ 2) ^ 2 by ring] at he
  have hm := qPochhammerInfinity_mul_neg (q ^ 2) (q ^ 2) hq2
  have hc :
      qPochhammerInfinity (q ^ 2) ((q ^ 2) ^ 2) *
        qPochhammerInfinity (-(q ^ 2)) (q ^ 2) = 1 := by
    apply mul_right_cancel₀ (qPochhammerInfinity_ne_zero_of_norm_lt_one
      ((q ^ 2) ^ 2) ((q ^ 2) ^ 2) hq4 hq4)
    calc
      _ = qPochhammerInfinity (q ^ 2) (q ^ 2) *
          qPochhammerInfinity (-(q ^ 2)) (q ^ 2) := by rw [he]; ring
      _ = qPochhammerInfinity ((q ^ 2) ^ 2) ((q ^ 2) ^ 2) := hm
      _ = _ := by rw [one_mul]
  have hs := qPochhammerInfinity_even_odd q (-q) (by simpa using hq)
  rw [neg_sq, show q * -q = -(q ^ 2) by ring] at hs
  rw [hs]
  calc
    _ = (qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (-q) (q ^ 2)) *
        qPochhammerInfinity (-(q ^ 2)) (q ^ 2) := by ring
    _ = _ := by rw [qPochhammerInfinity_mul_neg q (q ^ 2) hq2, hc]


private lemma theta_real_even_odd (a q : ℝ) (hq : |q| < 1) :
    realQPoch a q =
      realQPoch a (q ^ 2) * realQPoch (a * q) (q ^ 2) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, ofReal_realQPoch _ _ hq,
    ofReal_realQPoch _ _ (theta_abs_sq_lt q hq), Complex.ofReal_pow]
  exact qPochhammerInfinity_even_odd (a : ℂ) (q : ℂ) (by simpa using hq)

private lemma theta_real_mul_neg (a q : ℝ) (hq : |q| < 1) :
    realQPoch a q * realQPoch (-a) q =
      realQPoch (a ^ 2) (q ^ 2) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, ofReal_realQPoch _ _ hq,
    ofReal_realQPoch _ _ (theta_abs_sq_lt q hq), Complex.ofReal_neg,
    Complex.ofReal_pow]
  exact qPochhammerInfinity_mul_neg (a : ℂ) (q : ℂ) (by simpa using hq)

private lemma theta_product_re (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : |a * b| < 1) :
    (ramanujanTheta (a : ℂ) (b : ℂ)).re =
      realQPoch (-a) (a * b) * realQPoch (-b) (a * b) *
        realQPoch (a * b) (a * b) := by
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  have hnorm : ‖(a : ℂ) * (b : ℂ)‖ < 1 := by
    rw [← Complex.ofReal_mul]
    simpa using hab
  rw [ramanujanTheta_eq_thetaProduct _ _ haC hbC hnorm]
  unfold ramanujanThetaProduct
  have he₁ := ofReal_realQPoch (-a) (a * b) hab
  have he₂ := ofReal_realQPoch (-b) (a * b) hab
  have he₃ := ofReal_realQPoch (a * b) (a * b) hab
  simp only [Complex.ofReal_neg, Complex.ofReal_mul] at he₁ he₂ he₃
  rw [← he₁, ← he₂, ← he₃]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re]

/-- Jacobi's triple product for theta_2.
Source context: Andrews--Berndt, Lost Notebook I, Sec. 5.4;
Berndt, Notebooks V, Ch. 34. -/
theorem thetaTwo_product (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    thetaTwo q =
      2 * q ^ ((1 : ℝ) / 4) * realQPoch (q ^ 2) (q ^ 2) *
        realQPoch (-(q ^ 2)) (q ^ 2) ^ 2 := by
  have hx : |q| < 1 := by simpa [abs_of_pos hq0] using hq1
  have hx2 := theta_abs_sq_lt q hx
  have ht := theta_product_re (q ^ 2) 1 (pow_ne_zero _ hq0.ne')
    one_ne_zero (by simpa only [mul_one] using hx2)
  simp only [Complex.ofReal_pow, Complex.ofReal_one, mul_one] at ht
  have hs : realQPoch (-1) (q ^ 2) = 2 * realQPoch (-(q ^ 2)) (q ^ 2) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_mul, ofReal_realQPoch _ _ hx2,
      Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_pow]
    exact qPochhammerInfinity_neg_one_shift ((q : ℂ) ^ 2)
      (by rw [← Complex.ofReal_pow]; simpa using hx2)
  unfold thetaTwo
  rw [ht, hs]
  ring

/-- Jacobi's triple product for theta_3.
Source context: Andrews--Berndt, Lost Notebook I, Sec. 5.4;
Berndt, Notebooks V, Ch. 34. -/
theorem thetaThree_product (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    thetaThree q =
      realQPoch (q ^ 2) (q ^ 2) * realQPoch (-q) (q ^ 2) ^ 2 := by
  have hx : |q| < 1 := by simpa [abs_of_pos hq0] using hq1
  have ht := theta_product_re q q hq0.ne' hq0.ne'
    (by simpa only [pow_two] using theta_abs_sq_lt q hx)
  unfold thetaThree
  rw [ht, ← pow_two q]
  ring

/-- Jacobi's triple product for theta_4.
Source context: Andrews--Berndt, Lost Notebook I, Sec. 5.4;
Berndt, Notebooks V, Ch. 34. -/
theorem thetaFour_product (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    thetaFour q =
      realQPoch (q ^ 2) (q ^ 2) * realQPoch q (q ^ 2) ^ 2 := by
  have hx : |q| < 1 := by simpa [abs_of_pos hq0] using hq1
  have ht := theta_product_re (-q) (-q) (neg_ne_zero.mpr hq0.ne')
    (neg_ne_zero.mpr hq0.ne') (by
      rw [show (-q) * (-q) = q ^ 2 by ring]
      exact theta_abs_sq_lt q hx)
  simp only [neg_neg, Complex.ofReal_neg, show (-q) * (-q) = q ^ 2 by ring] at ht
  unfold thetaFour
  rw [ht]
  ring

/-- All three theta constants are strictly positive on the real nome interval.
Source context: Andrews--Berndt, Lost Notebook I, Sec. 5.4;
Berndt, Notebooks V, Ch. 34. -/
theorem theta_constants_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < thetaTwo q ∧ 0 < thetaThree q ∧ 0 < thetaFour q := by
  have hx : |q| < 1 := by simpa [abs_of_pos hq0] using hq1
  have hx2 := theta_abs_sq_lt q hx
  have hE := realQPoch_pos (q ^ 2) (q ^ 2) hx2 hx2
  have hU := realQPoch_pos (-q) (q ^ 2) (by simpa only [abs_neg] using hx) hx2
  have hV := realQPoch_pos q (q ^ 2) hx hx2
  have hW := realQPoch_pos (-(q ^ 2)) (q ^ 2)
    (by simpa only [abs_neg] using hx2) hx2
  have hroot := Real.rpow_pos_of_pos hq0 ((1 : ℝ) / 4)
  rw [thetaTwo_product q hq0 hq1, thetaThree_product q hq0 hq1,
    thetaFour_product q hq0 hq1]
  exact ⟨mul_pos (mul_pos (mul_pos (by norm_num) hroot) hE) (pow_pos hW _),
    mul_pos hE (pow_pos hU _), mul_pos hE (pow_pos hV _)⟩

/-! Bilateral series and the index-two lattice. The bijection below is
the parity construction of RRDegreeTwoLattice, kept local to avoid importing
the unrelated degree-two RR certificate. -/

private def tcResidue (m n : ℤ) : Fin 2 :=
  ⟨Int.toNat ((m+n)%2), by
    have h0 : 0 ≤ (m+n)%2 := Int.emod_nonneg _ (by norm_num)
    have h2 : (m+n)%2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
    have hc := Int.toNat_of_nonneg h0
    omega⟩

/-- Bijection between (Fin 2 × ℤ × ℤ) and (ℤ × ℤ). -/
private def tcParity : (Fin 2 × ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.2.1+p.2.2+(p.1.val : ℤ), p.2.1-p.2.2)
  invFun p :=
    (tcResidue p.1 p.2, (p.1+p.2)/2, (p.1+p.2)/2-p.2)
  left_inv p := by
    rcases p with ⟨r,s,t⟩
    have hr0 : 0 ≤ (r.val : ℤ) := by positivity
    have hr2 : (r.val : ℤ) < 2 := by exact_mod_cast r.isLt
    have hm : (s+t+(r.val : ℤ)+(s-t))%2 = (r.val : ℤ) := by omega
    have hd : (s+t+(r.val : ℤ)+(s-t))/2 = s := by omega
    apply Prod.ext
    · apply Fin.ext
      change Int.toNat ((s+t+(r.val : ℤ)+(s-t))%2) = r.val
      rw [hm]
      simp
    · change ((s+t+(r.val : ℤ)+(s-t))/2,
          (s+t+(r.val : ℤ)+(s-t))/2-(s-t)) = (s,t)
      rw [hd]
      congr 1
      ring
  right_inv p := by
    rcases p with ⟨m,n⟩
    have h0 : 0 ≤ (m+n)%2 := Int.emod_nonneg _ (by norm_num)
    have hc := Int.toNat_of_nonneg h0
    change ((m+n)/2+((m+n)/2-n)+
        (Int.toNat ((m+n)%2) : ℤ),
        (m+n)/2-((m+n)/2-n)) = (m,n)
    rw [hc]
    apply Prod.ext <;> dsimp <;> omega


private noncomputable def tcA (q : ℝ) (n : ℤ) : ℝ :=
  q ^ (n ^ 2)

private noncomputable def tcB (q : ℝ) (n : ℤ) : ℝ :=
  q ^ (n ^ 2 + n)

private noncomputable def tcC (q : ℝ) (n : ℤ) : ℝ :=
  (-1 : ℝ) ^ n * q ^ (n ^ 2)

private noncomputable def tcBval (q : ℝ) : ℝ :=
  (ramanujanTheta ((q : ℂ) ^ 2) 1).re

private lemma tc_real_hasSum (a b : ℂ) (f : ℤ → ℝ)
    (hab : ‖a*b‖ < 1)
    (h : ∀ n, ramanujanThetaTerm a b n = (f n : ℂ)) :
    HasSum f (ramanujanTheta a b).re := by
  have hs : Summable (ramanujanThetaTerm a b) :=
    thetaSummable_of_norm_mul_lt_one a b hab
  have ht : HasSum (fun n => (ramanujanThetaTerm a b n).re)
      (ramanujanTheta a b).re := Complex.hasSum_re hs.hasSum
  simpa only [h, Complex.ofReal_re] using ht

private lemma tc_complex_sq_disk (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    ‖(q : ℂ) ^ 2‖ < 1 := by
  rw [norm_pow]
  have h : ‖(q : ℂ)‖ < 1 := by simpa [abs_of_pos hq0] using hq1
  exact pow_lt_one₀ (norm_nonneg _) h (by norm_num)

private lemma tc_hasA (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (tcA q) (thetaThree q) := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  unfold thetaThree
  refine tc_real_hasSum (q : ℂ) (q : ℂ) (tcA q) ?_ ?_
  · rw [← pow_two]
    exact tc_complex_sq_disk q hq0 hq1
  · intro n
    rw [thetaTerm_eq_jacobiTerm_of_sq (q : ℂ) (q : ℂ) (q : ℂ)
      hqC hqC (by ring) n, div_self hqC, one_zpow, one_mul]
    simp only [tcA, Complex.ofReal_zpow]

private lemma tc_hasB (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (tcB q) (tcBval q) := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  unfold tcBval
  refine tc_real_hasSum ((q : ℂ)^2) 1 (tcB q) ?_ ?_
  · rw [mul_one]
    exact tc_complex_sq_disk q hq0 hq1
  · intro n
    rw [thetaTerm_eq_jacobiTerm_of_sq ((q : ℂ)^2) 1 (q : ℂ)
      (pow_ne_zero 2 hqC) one_ne_zero (by ring) n]
    rw [show (q : ℂ)^2 / (q : ℂ) = (q : ℂ) by
      field_simp [hqC] <;> ring, ← zpow_add₀ hqC]
    simp only [tcB, Complex.ofReal_zpow]
    rw [add_comm n (n^2)]

private lemma tc_hasC (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (tcC q) (thetaFour q) := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  unfold thetaFour
  refine tc_real_hasSum (-(q : ℂ)) (-(q : ℂ)) (tcC q) ?_ ?_
  · rw [← pow_two, neg_sq]
    exact tc_complex_sq_disk q hq0 hq1
  · intro n
    rw [thetaTerm_eq_jacobiTerm_of_sq (-(q : ℂ)) (-(q : ℂ)) (q : ℂ)
      (neg_ne_zero.mpr hqC) (neg_ne_zero.mpr hqC) (by ring) n]
    rw [show -(q : ℂ) / (q : ℂ) = -1 by
      field_simp [hqC] <;> ring]
    simp only [tcC, Complex.ofReal_mul, Complex.ofReal_zpow,
      Complex.ofReal_neg, Complex.ofReal_one]

private lemma tc_pair_hasSum {f g : ℤ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun p : ℤ × ℤ => f p.1 * g p.2) (a*b) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

private lemma tc_sq_zpow (q : ℝ) (n : ℤ) :
    (q ^ (2 : ℕ)) ^ n = q ^ ((2 : ℤ)*n) := by
  calc
    (q ^ (2 : ℕ)) ^ n = (q ^ ((2 : ℕ) : ℤ)) ^ n := by
      simp only [zpow_natCast]
    _ = q ^ ((2 : ℤ)*n) := by
      rw [zpow_mul]
      exact congrArg (fun k : ℤ => (q ^ k) ^ n)
        (by decide : ((2 : ℕ) : ℤ) = (2 : ℤ))

private lemma tc_even_gauss (q : ℝ) (hq : q ≠ 0) (u v : ℤ) :
    q ^ ((u+v)^2) * q ^ ((u-v)^2) =
      tcA (q^2) u * tcA (q^2) v := by
  unfold tcA
  rw [tc_sq_zpow, tc_sq_zpow, ← zpow_add₀ hq, ← zpow_add₀ hq]
  congr 1 <;> ring

private lemma tc_odd_gauss (q : ℝ) (hq : q ≠ 0) (u v : ℤ) :
    q ^ ((u+v+1)^2) * q ^ ((u-v)^2) =
      q * (tcB (q^2) u * tcB (q^2) v) := by
  calc
    _ = q ^ ((u+v+1)^2 + (u-v)^2) := (zpow_add₀ hq _ _).symm
    _ = q ^ (1 + (2*(u^2+u) + 2*(v^2+v))) := by
      congr 1 <;> ring
    _ = _ := by
      unfold tcB
      rw [zpow_add₀ hq 1 (2*(u^2+u)+2*(v^2+v)), zpow_one,
        zpow_add₀ hq (2*(u^2+u)) (2*(v^2+v)),
        tc_sq_zpow, tc_sq_zpow]

private lemma tc_two_sq_at_sq (q : ℝ) (hq0 : 0 < q) :
    thetaTwo (q^2) ^ 2 = q * tcBval (q^2) ^ 2 := by
  have hroot : ((q ^ (2 : ℕ)) ^ ((1 : ℝ)/4)) ^ (2 : ℕ) = q := by
    calc
      _ = (q ^ (2 : ℕ)) ^ ((1 : ℝ)/2) := by
        rw [← Real.rpow_mul_natCast (sq_nonneg q) ((1 : ℝ)/4) 2]
        congr 1 <;> norm_num
      _ = q ^ ((2 : ℝ)*(1/2)) :=
        (Real.rpow_natCast_mul hq0.le 2 ((1 : ℝ)/2)).symm
      _ = q := by rw [show (2 : ℝ)*(1/2) = 1 by norm_num, Real.rpow_one]
  change (((q^2) ^ ((1 : ℝ)/4)) * tcBval (q^2)) ^ 2 =
    q * tcBval (q^2)^2
  rw [mul_pow, hroot]

private lemma tc_signed_dup (q s a : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hs0 : s ≠ 0) (hs2 : s ^ (2 : ℤ) = 1)
    (ha : HasSum (fun n : ℤ => s^n * q^(n^2)) a) :
    a^2 = thetaThree (q^2)^2 + s * thetaTwo (q^2)^2 := by
  have hq20 : 0 < q^2 := pow_pos hq0 _
  have hq21 : q^2 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
  let f : ℤ → ℝ := fun n => s^n * q^(n^2)
  let w : ℤ × ℤ → ℝ := fun p => f p.1 * f p.2
  have hf : HasSum f a := ha
  have hw : HasSum w (a*a) := tc_pair_hasSum hf hf
  let w' : Fin 2 × ℤ × ℤ → ℝ := fun p => w (tcParity p)
  have hw' : Summable w' := (tcParity.summable_iff (f := w)).mpr hw.summable
  have he (p : ℤ × ℤ) :
      w' (0,p) = tcA (q^2) p.1 * tcA (q^2) p.2 := by
    rcases p with ⟨u,v⟩
    change (s^(u+v+0)*q^((u+v+0)^2)) *
      (s^(u-v)*q^((u-v)^2)) = _
    simp only [add_zero]
    have hs : s^(u+v)*s^(u-v) = 1 := by
      rw [← zpow_add₀ hs0, show u+v+(u-v) = 2*u by ring,
        zpow_mul, hs2, one_zpow]
    calc
      _ = (s^(u+v)*s^(u-v)) * (q^((u+v)^2)*q^((u-v)^2)) := by ring
      _ = _ := by rw [hs, one_mul, tc_even_gauss q hq0.ne']
  have ho (p : ℤ × ℤ) :
      w' (1,p) = s*q*(tcB (q^2) p.1 * tcB (q^2) p.2) := by
    rcases p with ⟨u,v⟩
    change (s^(u+v+1)*q^((u+v+1)^2)) *
      (s^(u-v)*q^((u-v)^2)) = _
    have hs : s^(u+v+1)*s^(u-v) = s := by
      rw [← zpow_add₀ hs0, show u+v+1+(u-v) = 2*u+1 by ring,
        zpow_add₀ hs0, zpow_mul, hs2, one_zpow, one_mul, zpow_one]
    calc
      _ = (s^(u+v+1)*s^(u-v)) * (q^((u+v+1)^2)*q^((u-v)^2)) := by ring
      _ = _ := by rw [hs, tc_odd_gauss q hq0.ne']; ring
  have hA := tc_hasA (q^2) hq20 hq21
  have hB := tc_hasB (q^2) hq20 hq21
  have hEven : (∑' p : ℤ × ℤ, w' (0,p)) = thetaThree (q^2)^2 := by
    calc
      _ = ∑' p : ℤ × ℤ, (tcA (q^2) p.1 * tcA (q^2) p.2) :=
        tsum_congr he
      _ = _ := by simpa only [pow_two] using (tc_pair_hasSum hA hA).tsum_eq
  have hOdd : (∑' p : ℤ × ℤ, w' (1,p)) = s*thetaTwo (q^2)^2 := by
    calc
      _ = ∑' p : ℤ × ℤ, (s*q*(tcB (q^2) p.1 * tcB (q^2) p.2)) :=
        tsum_congr ho
      _ = (s*q)*(∑' p : ℤ × ℤ, (tcB (q^2) p.1 * tcB (q^2) p.2)) :=
        tsum_mul_left
      _ = (s*q)*(tcBval (q^2)*tcBval (q^2)) := by
        rw [(tc_pair_hasSum hB hB).tsum_eq]
      _ = _ := by rw [tc_two_sq_at_sq q hq0]; ring
  calc
    a^2 = ∑' p : ℤ × ℤ, w p := by simpa only [pow_two] using hw.tsum_eq.symm
    _ = ∑' p : Fin 2 × ℤ × ℤ, w' p := (tcParity.tsum_eq w).symm
    _ = (∑' p : ℤ × ℤ, w' (0,p)) + (∑' p : ℤ × ℤ, w' (1,p)) := by
      rw [hw'.tsum_prod, tsum_fintype, Fin.sum_univ_two]
    _ = _ := by rw [hEven, hOdd]

-- The third duplication identity follows from the product formulas;
-- no second lattice dissection is required.
private lemma tc_two_dup (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    thetaTwo q^2 = 2 * thetaTwo (q^2) * thetaThree (q^2) := by
  have hq20 : 0 < q^2 := pow_pos hq0 _
  have hq21 : q^2 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
  have hq2 : |q^2| < 1 := by simpa [abs_of_pos hq20] using hq21
  have hE := theta_real_mul_neg (q^2) (q^2) hq2
  have hW := theta_real_even_odd (-(q^2)) (q^2) hq2
  rw [show -(q^2)*q^2 = -((q^2)^2) by ring] at hW
  have hp : (q^((1:ℝ)/4))^(2:ℕ) = (q^2)^((1:ℝ)/4) := by
    rw [← Real.rpow_mul_natCast hq0.le ((1:ℝ)/4) 2,
      ← Real.rpow_natCast_mul hq0.le 2 ((1:ℝ)/4)]
    congr 1 <;> norm_num
  rw [thetaTwo_product q hq0 hq1, thetaTwo_product (q^2) hq20 hq21,
    thetaThree_product (q^2) hq20 hq21]
  calc
    _ = 4 * (q^((1:ℝ)/4))^(2:ℕ) *
        (realQPoch (q^2) (q^2)*realQPoch (-(q^2)) (q^2))^2 *
        realQPoch (-(q^2)) (q^2)^2 := by ring
    _ = _ := by rw [hp, hE, hW]; ring


/-- The three theta duplication identities obtained by splitting a double
bilateral sum into parity classes.
Source context: Andrews--Berndt, Lost Notebook I, Sec. 5.4;
Berndt, Notebooks V, Ch. 34. -/
theorem theta_duplication (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    thetaThree q ^ 2 = thetaThree (q ^ 2) ^ 2 + thetaTwo (q ^ 2) ^ 2 ∧
    thetaFour q ^ 2 = thetaThree (q ^ 2) ^ 2 - thetaTwo (q ^ 2) ^ 2 ∧
    thetaTwo q ^ 2 = 2 * thetaTwo (q ^ 2) * thetaThree (q ^ 2) := by
  have hA : HasSum (fun n : ℤ => (1:ℝ)^n * q^(n^2)) (thetaThree q) := by
    first | exact tc_hasA q hq0 hq1 | (have hsimpa_aux := tc_hasA q hq0 hq1; simp only [one_zpow, one_mul, tcA] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := tc_hasA q hq0 hq1; simp only [one_zpow, one_mul, tcA] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa only [one_zpow, one_mul, tcA] using tc_hasA q hq0 hq1
  have hC : HasSum (fun n : ℤ => (-1:ℝ)^n * q^(n^2)) (thetaFour q) :=
    tc_hasC q hq0 hq1
  refine ⟨?_, ?_, tc_two_dup q hq0 hq1⟩
  · simpa only [one_mul] using tc_signed_dup q 1 (thetaThree q) hq0 hq1
      one_ne_zero (by norm_num) hA
  · simpa only [neg_one_mul, sub_eq_add_neg] using tc_signed_dup q (-1)
      (thetaFour q) hq0 hq1 (by norm_num) (by norm_num) hC

/-- Jacobi's quartic identity, an algebraic consequence of duplication.
Source context: Andrews--Berndt, Lost Notebook I, Sec. 5.4;
Berndt, Notebooks V, Ch. 34. -/
theorem theta_quartic (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    thetaThree q ^ 4 = thetaTwo q ^ 4 + thetaFour q ^ 4 := by
  obtain ⟨h3,h4,h2⟩ := theta_duplication q hq0 hq1
  calc
    thetaThree q^4 = (thetaThree q^2)^2 := by ring
    _ = (thetaThree (q^2)^2 + thetaTwo (q^2)^2)^2 := by rw [h3]
    _ = (2*thetaTwo (q^2)*thetaThree (q^2))^2 +
        (thetaThree (q^2)^2-thetaTwo (q^2)^2)^2 := by ring
    _ = thetaTwo q^4 + thetaFour q^4 := by rw [← h2, ← h4]; ring

/-- The theta ratios are genuine complementary moduli on 0 < q < 1.
Source context: Andrews--Berndt, Lost Notebook I, Sec. 5.4;
Berndt, Notebooks V, Ch. 34. -/
theorem theta_modulus_properties (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < thetaModulus q ∧ thetaModulus q < 1 ∧
      compl (thetaModulus q) = thetaComplement q := by
  obtain ⟨h2,h3,h4⟩ := theta_constants_pos q hq0 hq1
  have h := theta_quartic q hq0 hq1
  have hlt : thetaTwo q^2 < thetaThree q^2 := by
    by_contra! hn
    have hp := mul_le_mul hn hn (sq_nonneg (thetaThree q))
      (sq_nonneg (thetaTwo q))
    nlinarith only [hp, h, pow_pos h4 4]
  have h3sq : 0 < thetaThree q^2 := pow_pos h3 _
  have hc : 0 ≤ thetaFour q^2 / thetaThree q^2 := by positivity
  have he : 1 - (thetaTwo q^2 / thetaThree q^2)^2 =
      (thetaFour q^2 / thetaThree q^2)^2 := by
    field_simp [h3.ne'] <;> nlinarith only [h]
  unfold thetaModulus thetaComplement ClassInvariantDefs.compl
  exact ⟨div_pos (pow_pos h2 _) h3sq, (div_lt_one h3sq).2 hlt,
    by rw [he, Real.sqrt_sq hc]⟩

/-! Imaginary-axis specializations of Mathlib's two-variable theta. -/

private lemma tc_nome_pos (r : ℝ) : 0 < ratioNome r :=
  Real.exp_pos _

private lemma tc_nome_lt (r : ℝ) (hr : 0 < r) : ratioNome r < 1 := by
  unfold ratioNome
  apply Real.exp_lt_one_iff.mpr
  linarith only [mul_pos Real.pi_pos hr]

private def tcTau (r : ℝ) : ℂ := (r : ℂ)*Complex.I

private lemma tc_tau_ne_zero (r : ℝ) (hr : 0 < r) : tcTau r ≠ 0 := by
  unfold tcTau
  exact mul_ne_zero (by exact_mod_cast hr.ne') Complex.I_ne_zero

private lemma tc_tau_inverse (r : ℝ) (hr : 0 < r) :
    -1 / tcTau r = tcTau (1/r) := by
  apply (div_eq_iff (tc_tau_ne_zero r hr)).2
  unfold tcTau
  have hx : (1/r)*r = (1:ℝ) := by field_simp [hr.ne']
  calc
    (-1 : ℂ) = ((1/r*r : ℝ) : ℂ) * Complex.I^2 := by
      rw [hx, Complex.ofReal_one, one_mul, Complex.I_sq]
    _ = _ := by push_cast; ring

private lemma tc_tau_scale (r : ℝ) (hr : 0 < r) :
    (-Complex.I * tcTau r) ^ (1/2 : ℂ) = (Real.sqrt r : ℂ) := by
  have he : -Complex.I * tcTau r = (r : ℂ) := by
    unfold tcTau
    calc
      _ = -(r : ℂ)*Complex.I^2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [he, Real.sqrt_eq_rpow, Complex.ofReal_cpow hr.le] <;> norm_num

private lemma tc_exp_int (r : ℝ) (n : ℤ) :
    Complex.exp ((n : ℂ)*((-Real.pi*r : ℝ) : ℂ)) =
      ((ratioNome r ^ n : ℝ) : ℂ) := by
  simpa only [ratioNome, Complex.ofReal_zpow, Complex.ofReal_exp] using
    Complex.exp_int_mul ((-Real.pi*r : ℝ) : ℂ) n

private lemma tc_gauss_argument (r : ℝ) (n : ℤ) :
    (Real.pi : ℂ)*Complex.I*(n : ℂ)^2*tcTau r =
      ((n^2 : ℤ) : ℂ)*((-Real.pi*r : ℝ) : ℂ) := by
  unfold tcTau
  push_cast
  calc
    _ = (Real.pi : ℂ)*(n : ℂ)^2*(r : ℂ)*Complex.I^2 := by ring
    _ = _ := by rw [Complex.I_sq]; ring

private lemma tc_jacobi3 (r : ℝ) (hr : 0 < r) :
    (thetaThree (ratioNome r) : ℂ) = jacobiTheta₂ 0 (tcTau r) := by
  rw [← (tc_hasA (ratioNome r) (tc_nome_pos r) (tc_nome_lt r hr)).tsum_eq,
    Complex.ofReal_tsum]
  unfold jacobiTheta₂
  apply tsum_congr
  intro n
  simp only [tcA, jacobiTheta₂_term, mul_zero, zero_add, tc_gauss_argument]
  exact (tc_exp_int r (n^2)).symm

private lemma tc_jacobi4 (r : ℝ) (hr : 0 < r) :
    (thetaFour (ratioNome r) : ℂ) = jacobiTheta₂ (1/2) (tcTau r) := by
  rw [← (tc_hasC (ratioNome r) (tc_nome_pos r) (tc_nome_lt r hr)).tsum_eq,
    Complex.ofReal_tsum]
  unfold jacobiTheta₂
  apply tsum_congr
  intro n
  simp only [tcC, Complex.ofReal_mul, Complex.ofReal_zpow,
    Complex.ofReal_neg, Complex.ofReal_one, jacobiTheta₂_term,
    tc_gauss_argument]
  rw [show 2*(Real.pi : ℂ)*Complex.I*(n : ℂ)*(1/2) =
      (n : ℂ)*((Real.pi : ℂ)*Complex.I) by ring,
    Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have h := tc_exp_int r (n^2)
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_zpow] at h
  exact congrArg (fun x : ℂ => (-1 : ℂ)^n * x) h.symm

private lemma tc_jacobiB (r : ℝ) (hr : 0 < r) :
    (tcBval (ratioNome r) : ℂ) = jacobiTheta₂ (tcTau r / 2) (tcTau r) := by
  rw [← (tc_hasB (ratioNome r) (tc_nome_pos r) (tc_nome_lt r hr)).tsum_eq,
    Complex.ofReal_tsum]
  unfold jacobiTheta₂
  apply tsum_congr
  intro n
  have he : 2*(Real.pi : ℂ)*Complex.I*(n : ℂ)*(tcTau r/2) +
      (Real.pi : ℂ)*Complex.I*(n : ℂ)^2*tcTau r =
      ((n^2+n : ℤ) : ℂ)*((-Real.pi*r : ℝ) : ℂ) := by
    unfold tcTau
    push_cast
    calc
      _ = (Real.pi : ℂ)*((n : ℂ)^2+(n : ℂ))*(r : ℂ)*Complex.I^2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  simp only [tcB, jacobiTheta₂_term, he]
  exact (tc_exp_int r (n^2+n)).symm

private lemma tc_prefactor (r : ℝ) :
    Complex.exp ((Real.pi : ℂ)*Complex.I*tcTau r/4) =
      ((ratioNome r ^ ((1 : ℝ)/4) : ℝ) : ℂ) := by
  have he : (Real.pi : ℂ)*Complex.I*tcTau r/4 =
      ((-Real.pi*r/4 : ℝ) : ℂ) := by
    unfold tcTau
    push_cast
    calc
      _ = (Real.pi : ℂ)*(r : ℂ)*Complex.I^2/4 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [he, ← Complex.ofReal_exp]
  have hreal : Real.exp (-Real.pi*r/4) =
      ratioNome r ^ ((1 : ℝ)/4) := by
    unfold ratioNome
    rw [show -Real.pi*r/4 = (-Real.pi*r)*(1/4) by ring, Real.exp_mul]
  exact congrArg Complex.ofReal hreal

private lemma tc_jacobi2 (r : ℝ) (hr : 0 < r) :
    (thetaTwo (ratioNome r) : ℂ) =
      Complex.exp ((Real.pi : ℂ)*Complex.I*tcTau r/4) *
        jacobiTheta₂ (tcTau r/2) (tcTau r) := by
  change ((ratioNome r ^ ((1 : ℝ)/4) * tcBval (ratioNome r) : ℝ) : ℂ) = _
  rw [Complex.ofReal_mul, ← tc_prefactor r, tc_jacobiB r hr]

private lemma tc_scale_cancel (r a b : ℝ) (hr : 0 < r)
    (h : (a : ℂ) = (1/(Real.sqrt r : ℂ)) * (b : ℂ)) :
    b = Real.sqrt r*a := by
  have hs : (Real.sqrt r : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hr).ne'
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, h]
  field_simp [hs] <;> ring

private lemma tc_transform_three (r : ℝ) (hr : 0 < r) :
    thetaThree (ratioNome (1/r)) = Real.sqrt r * thetaThree (ratioNome r) := by
  have h := jacobiTheta₂_functional_equation (0 : ℂ) (tcTau r)
  rw [tc_tau_scale r hr, tc_tau_inverse r hr] at h
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, zero_div,
    Complex.exp_zero, mul_one] at h
  apply tc_scale_cancel r (thetaThree (ratioNome r))
    (thetaThree (ratioNome (1/r))) hr
  rw [tc_jacobi3 r hr, tc_jacobi3 (1/r) (one_div_pos.mpr hr)]
  exact h

private lemma tc_transform_four (r : ℝ) (hr : 0 < r) :
    thetaFour (ratioNome (1/r)) = Real.sqrt r * thetaTwo (ratioNome r) := by
  let z := tcTau r
  let A : ℂ := (Real.pi : ℂ)*Complex.I*z/4
  have hz : z ≠ 0 := tc_tau_ne_zero r hr
  have hdiv : (z/2)/z = (1/2:ℂ) := by field_simp [hz] <;> ring
  have harg : -(Real.pi : ℂ)*Complex.I*(z/2)^2/z = -A := by
    dsimp only [A]
    field_simp [hz] <;> ring
  have h := jacobiTheta₂_functional_equation (z/2) z
  change jacobiTheta₂ (z/2) z =
    1/(-Complex.I*z)^(1/2:ℂ) *
      Complex.exp (-(Real.pi : ℂ)*Complex.I*(z/2)^2/z) *
      jacobiTheta₂ ((z/2)/z) (-1/z) at h
  rw [harg, hdiv] at h
  have hs : (-Complex.I*z)^(1/2:ℂ) = (Real.sqrt r : ℂ) :=
    tc_tau_scale r hr
  have hi : -1/z = tcTau (1/r) := tc_tau_inverse r hr
  rw [hs, hi] at h
  apply tc_scale_cancel r (thetaTwo (ratioNome r))
    (thetaFour (ratioNome (1/r))) hr
  calc
    _ = Complex.exp A * jacobiTheta₂ (z/2) z := tc_jacobi2 r hr
    _ = Complex.exp A * (1/(Real.sqrt r : ℂ) * Complex.exp (-A) *
        jacobiTheta₂ (1/2) (tcTau (1/r))) :=
      congrArg (fun x : ℂ => Complex.exp A*x) h
    _ = (1/(Real.sqrt r : ℂ)) * (Complex.exp A * Complex.exp (-A)) *
        jacobiTheta₂ (1/2) (tcTau (1/r)) := by ring
    _ = _ := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one,
        ← tc_jacobi4 (1/r) (one_div_pos.mpr hr)]


/-- Imaginary-axis specializations of Jacobi's S transformation:
r is replaced by 1/r, and theta_2 and theta_4 are interchanged.
Source context: Andrews--Berndt, Lost Notebook I, Sec. 5.4;
Berndt, Notebooks V, Ch. 34. -/
theorem theta_imaginary_transform (r : ℝ) (hr : 0 < r) :
    thetaThree (ratioNome (1 / r)) = Real.sqrt r * thetaThree (ratioNome r) ∧
    thetaTwo (ratioNome (1 / r)) = Real.sqrt r * thetaFour (ratioNome r) ∧
    thetaFour (ratioNome (1 / r)) = Real.sqrt r * thetaTwo (ratioNome r) := by
  refine ⟨tc_transform_three r hr, ?_, tc_transform_four r hr⟩
  have h := tc_transform_four (1/r) (one_div_pos.mpr hr)
  have hrr : 1/(1/r) = r := by field_simp [hr.ne']
  have hs : Real.sqrt (1/r) = (Real.sqrt r)⁻¹ := by
    rw [one_div, Real.sqrt_inv]
  rw [hrr, hs] at h
  rw [h]
  field_simp [(Real.sqrt_pos.mpr hr).ne'] <;> ring


private lemma theta_euler_limit {f : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun m => realQPoch (f m) (f m)) atTop (𝓝 1) := by
  let E := RNotes.PartIII.Chapter06.Entry_6_4_3_Period.eulerDisk643
  have hE (x : ℝ) : realQPoch x x = (E (x : ℂ)).re := by
    unfold realQPoch qPochhammerInfinity
    dsimp only [E, RNotes.PartIII.Chapter06.Entry_6_4_3_Period.eulerDisk643]
    congr 1
    apply tprod_congr
    intro n
    simp only [qPochhammerFactor, pow_succ']
  have hc : ContinuousAt E 0 := by
    exact (RNotes.PartIII.Chapter06.Entry_6_4_3_Period.eulerDisk_differentiableOn643.differentiableAt
      (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)).continuousAt
  have hfc : Tendsto (fun m => (f m : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp hf
  have hlim := (Complex.continuous_re.tendsto (E 0)).comp (hc.tendsto.comp hfc)
  simpa only [Function.comp_def, ← hE, E,
    RNotes.PartIII.Chapter06.Entry_6_4_3_Period.eulerDisk_zero643,
    Complex.one_re] using hlim

private lemma theta_real_odd_euler (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    realQPoch x (x ^ 2) =
      realQPoch x x / realQPoch (x ^ 2) (x ^ 2) := by
  have hx : |x| < 1 := by simpa [abs_of_pos hx0] using hx1
  have hx2 := theta_abs_sq_lt x hx
  have h := theta_real_even_odd x x hx
  rw [← pow_two x] at h
  exact (eq_div_iff (realQPoch_pos _ _ hx2 hx2).ne').2 h.symm

private lemma theta_real_neg_euler (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    realQPoch (-x) x =
      realQPoch (x ^ 2) (x ^ 2) / realQPoch x x := by
  have hx : |x| < 1 := by simpa [abs_of_pos hx0] using hx1
  have h := theta_real_mul_neg x x hx
  apply (eq_div_iff (realQPoch_pos x x hx hx).ne').2
  simpa only [mul_comm] using h

private lemma theta_real_neg_odd (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    realQPoch (-x) (x ^ 2) =
      realQPoch (x ^ 2) ((x ^ 2) ^ 2) / realQPoch x (x ^ 2) := by
  have hx : |x| < 1 := by simpa [abs_of_pos hx0] using hx1
  have hx2 := theta_abs_sq_lt x hx
  have h := theta_real_mul_neg x (x ^ 2) hx2
  apply (eq_div_iff (realQPoch_pos x (x ^ 2) hx hx2).ne').2
  simpa only [mul_comm] using h

/-- As the nome is repeatedly squared, theta_3 and theta_4 tend to one,
and theta_2 tends to zero.
Source context: Andrews--Berndt, Lost Notebook I, Sec. 5.4;
Berndt, Notebooks V, Ch. 34. -/
theorem theta_dyadic_limits (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun m : ℕ => thetaThree (q ^ (2 ^ m : ℕ))) atTop (𝓝 1) ∧
    Tendsto (fun m : ℕ => thetaFour (q ^ (2 ^ m : ℕ))) atTop (𝓝 1) ∧
    Tendsto (fun m : ℕ => thetaTwo (q ^ (2 ^ m : ℕ))) atTop (𝓝 0) := by
  let u : ℕ → ℝ := fun m => q ^ (2 ^ m : ℕ)
  have hu0 (m : ℕ) : 0 < u m := pow_pos hq0 _
  have hu1 (m : ℕ) : u m < 1 :=
    pow_lt_one₀ hq0.le hq1 (by positivity)
  have hu : Tendsto u atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2))
  have hu2 : Tendsto (fun m => u m ^ 2) atTop (𝓝 0) := by
    simpa using hu.pow 2
  have hu4 : Tendsto (fun m => (u m ^ 2) ^ 2) atTop (𝓝 0) := by
    simpa using hu2.pow 2
  have hu20 (m : ℕ) : 0 < u m ^ 2 := pow_pos (hu0 m) _
  have hu21 (m : ℕ) : u m ^ 2 < 1 :=
    pow_lt_one₀ (hu0 m).le (hu1 m) (by norm_num)
  have hE1 := theta_euler_limit hu
  have hE2 := theta_euler_limit hu2
  have hE4 := theta_euler_limit hu4
  have hV : Tendsto (fun m => realQPoch (u m) (u m ^ 2)) atTop (𝓝 1) := by
    have ht : Tendsto (fun m =>
        realQPoch (u m) (u m) / realQPoch (u m ^ 2) (u m ^ 2))
        atTop (𝓝 (1 : ℝ)) := by
      first | exact hE1.div hE2 (one_ne_zero : (1 : ℝ) ≠ 0) | (have hsimpa_aux := hE1.div hE2 (one_ne_zero : (1 : ℝ) ≠ 0); simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hE1.div hE2 (one_ne_zero : (1 : ℝ) ≠ 0); simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hE1.div hE2 (one_ne_zero : (1 : ℝ) ≠ 0)
    exact ht.congr (fun m => (theta_real_odd_euler _ (hu0 m) (hu1 m)).symm)
  have hV2 : Tendsto (fun m => realQPoch (u m ^ 2) ((u m ^ 2) ^ 2))
      atTop (𝓝 1) := by
    have ht : Tendsto (fun m =>
        realQPoch (u m ^ 2) (u m ^ 2) /
          realQPoch ((u m ^ 2) ^ 2) ((u m ^ 2) ^ 2))
        atTop (𝓝 (1 : ℝ)) := by
      first | exact hE2.div hE4 (one_ne_zero : (1 : ℝ) ≠ 0) | (have hsimpa_aux := hE2.div hE4 (one_ne_zero : (1 : ℝ) ≠ 0); simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hE2.div hE4 (one_ne_zero : (1 : ℝ) ≠ 0); simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hE2.div hE4 (one_ne_zero : (1 : ℝ) ≠ 0)
    exact ht.congr (fun m => (theta_real_odd_euler _ (hu20 m) (hu21 m)).symm)
  have hW : Tendsto (fun m => realQPoch (-(u m ^ 2)) (u m ^ 2))
      atTop (𝓝 1) := by
    have ht : Tendsto (fun m =>
        realQPoch ((u m ^ 2) ^ 2) ((u m ^ 2) ^ 2) /
          realQPoch (u m ^ 2) (u m ^ 2))
        atTop (𝓝 (1 : ℝ)) := by
      first | exact hE4.div hE2 (one_ne_zero : (1 : ℝ) ≠ 0) | (have hsimpa_aux := hE4.div hE2 (one_ne_zero : (1 : ℝ) ≠ 0); simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hE4.div hE2 (one_ne_zero : (1 : ℝ) ≠ 0); simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hE4.div hE2 (one_ne_zero : (1 : ℝ) ≠ 0)
    exact ht.congr (fun m => (theta_real_neg_euler _ (hu20 m) (hu21 m)).symm)
  have hU : Tendsto (fun m => realQPoch (-(u m)) (u m ^ 2))
      atTop (𝓝 1) := by
    have ht : Tendsto (fun m =>
        realQPoch (u m ^ 2) ((u m ^ 2) ^ 2) /
          realQPoch (u m) (u m ^ 2))
        atTop (𝓝 (1 : ℝ)) := by
      first | exact hV2.div hV (one_ne_zero : (1 : ℝ) ≠ 0) | (have hsimpa_aux := hV2.div hV (one_ne_zero : (1 : ℝ) ≠ 0); simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hV2.div hV (one_ne_zero : (1 : ℝ) ≠ 0); simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hV2.div hV (one_ne_zero : (1 : ℝ) ≠ 0)
    exact ht.congr (fun m => (theta_real_neg_odd _ (hu0 m) (hu1 m)).symm)
  have hroot : Tendsto (fun m => u m ^ ((1 : ℝ) / 4)) atTop (𝓝 0) := by
    have ht := (Real.continuousAt_rpow_const 0 ((1 : ℝ) / 4)
      (Or.inr (by norm_num))).tendsto.comp hu
    simpa only [Function.comp_def,
      Real.zero_rpow (by norm_num : (1 : ℝ) / 4 ≠ 0)] using ht
  have h3 : Tendsto (fun m =>
      realQPoch (u m ^ 2) (u m ^ 2) * realQPoch (-(u m)) (u m ^ 2) ^ 2)
      atTop (𝓝 1) := by
    simpa using hE2.mul (hU.pow 2)
  have h4 : Tendsto (fun m =>
      realQPoch (u m ^ 2) (u m ^ 2) * realQPoch (u m) (u m ^ 2) ^ 2)
      atTop (𝓝 1) := by
    simpa using hE2.mul (hV.pow 2)
  have h2 : Tendsto (fun m =>
      2 * u m ^ ((1 : ℝ) / 4) * realQPoch (u m ^ 2) (u m ^ 2) *
        realQPoch (-(u m ^ 2)) (u m ^ 2) ^ 2)
      atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := (2 : ℝ))).mul hroot).mul hE2).mul
      (hW.pow 2)
  exact ⟨h3.congr (fun m => (thetaThree_product _ (hu0 m) (hu1 m)).symm),
    h4.congr (fun m => (thetaFour_product _ (hu0 m) (hu1 m)).symm),
    h2.congr (fun m => (thetaTwo_product _ (hu0 m) (hu1 m)).symm)⟩

/-- Theta-product reduction of k*k': combine the three Jacobi products
with (C) and the even/odd splitting of (q;-q)_infinity.
Source: Andrews--Berndt, Lost Notebook I, Sec. 5.4;
Berndt, Notebooks V, Ch. 34. -/
theorem theta_moduli_product (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    thetaModulus q * thetaComplement q =
      4 * q ^ ((1 : ℝ) / 2) * realQPoch q (-q) ^ 12 := by
  have hx : |q| < 1 := by simpa [abs_of_pos hq0] using hq1
  have hx2 := theta_abs_sq_lt q hx
  have hn : |-q| < 1 := by simpa only [abs_neg] using hx
  let E := realQPoch (q ^ 2) (q ^ 2)
  let U := realQPoch (-q) (q ^ 2)
  let V := realQPoch q (q ^ 2)
  let W := realQPoch (-(q ^ 2)) (q ^ 2)
  let A := realQPoch q (-q)
  have hE : E ≠ 0 := (realQPoch_pos _ _ hx2 hx2).ne'
  have hU : U ≠ 0 := (realQPoch_pos _ _ hn hx2).ne'
  have hA : A = V * W := by
    have h := theta_real_even_odd q (-q) hn
    rw [neg_sq, show q * -q = -(q ^ 2) by ring] at h
    exact h
  have hAU : A * U = 1 := by
    apply Complex.ofReal_injective
    dsimp only [A, U]
    simp only [Complex.ofReal_mul, ofReal_realQPoch _ _ hn,
      ofReal_realQPoch _ _ hx2, Complex.ofReal_neg,
      Complex.ofReal_pow, Complex.ofReal_one]
    exact alternating_product_mul (q : ℂ) (by simpa using hx)
  have hi : U⁻¹ = A := by
    rw [← one_div]
    exact ((eq_div_iff hU).2 hAU).symm
  have hpow : (q ^ ((1 : ℝ) / 4)) ^ (2 : ℕ) = q ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_mul_natCast hq0.le ((1 : ℝ) / 4) 2]
    congr 1 <;> norm_num
  unfold thetaModulus thetaComplement
  rw [thetaTwo_product q hq0 hq1, thetaThree_product q hq0 hq1,
    thetaFour_product q hq0 hq1]
  change (2 * q ^ ((1 : ℝ) / 4) * E * W ^ 2) ^ 2 / (E * U ^ 2) ^ 2 *
      ((E * V ^ 2) ^ 2 / (E * U ^ 2) ^ 2) =
        4 * q ^ ((1 : ℝ) / 2) * A ^ 12
  calc
    _ = 4 * (q ^ ((1 : ℝ) / 4)) ^ (2 : ℕ) * (V * W) ^ 4 / U ^ 8 := by
      field_simp [hE, hU] <;> ring
    _ = 4 * q ^ ((1 : ℝ) / 2) * A ^ 4 * A ^ 8 := by
      rw [hpow, ← hA, div_eq_mul_inv, ← inv_pow, hi]
    _ = _ := by ring

end RNotes.PartI.Chapter05.ThetaConstants


