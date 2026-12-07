-- Prove2me | Definitions.hex_6c.hex_29.Def_RNotes_PartI_Chapter17_Entry_17_2_1
-- name    : RNotes_PartI_Chapter17_Entry_17_2_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T03:06:54.82038+00:00
-- url     : https://prove2.me/theorems/6c29224f-9f42-5713-a3f4-90920c31bb69
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_2_1
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_2_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 17 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_2_1 of the rnote repository at 10f18208.

import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_d0.hex_74.Def_RNotes_PartI_Chapter02_RRQuinticProduct
import Definitions.hex_58.hex_85.Def_RNotes_PartI_Chapter03_RRDegreeTwoAnalytic
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 17.2.1

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 17.2.1.
The statement is the proposition `RNotes.PartI.Chapter17.e17201` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter17.Entry_17_2_1

open RNotes RNotes.PartI.Chapter17
open RNotes.PartI.Chapter02 (qPochR qPochR_pos)
open RNotes.PartI.Chapter01.Entry_1_3_1_Products (U residueProduct)
open RNotes.PartI.Chapter03.RRDegreeTwoAnalytic
  (pairR pairC pair_cast pair_pos poch_cast pair5_split1 pair5_split2
    real_cleared_certificate)

/-- The Chapter 17 real part is precisely the convergent real Euler product. -/
private lemma f_eq_real (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    f x = qPochR x x := by
  have h := poch_cast x x (by simpa [abs_of_pos hx0] using hx1)
  simpa only [f, Complex.ofReal_re] using (congrArg Complex.re h).symm

private lemma f_pos (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < f x := by
  rw [f_eq_real x hx0 hx1]
  exact qPochR_pos x x (by simpa [abs_of_pos hx0] using hx1)
    (by simpa [abs_of_pos hx0] using hx1)

private lemma f_cast (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    (f x : ℂ) = eulerFunction (x : ℂ) := by
  rw [f_eq_real x hx0 hx1]
  exact poch_cast x x (by simpa [abs_of_pos hx0] using hx1)

/-- Use the RR *product* only, not a separately defined continued-fraction
limit. This is the normalization in the quintic and degree-two certificates. -/
private noncomputable def rrProduct (q : ℝ) : ℝ :=
  rp q (1/5) * pairR q 1 5 1 / pairR q 1 5 2

private lemma rrProduct_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < rrProduct q := by
  unfold rrProduct rp
  exact div_pos
    (mul_pos (Real.rpow_pos_of_pos hq0 _)
      (pair_pos q hq0 hq1 5 1 (by decide) (by decide)))
    (pair_pos q hq0 hq1 5 2 (by decide) (by decide))

private lemma rrProduct_cast (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (rrProduct q : ℂ) = (rp q (1/5) : ℂ) * U (q : ℂ) := by
  unfold rrProduct
  rw [Complex.ofReal_div, Complex.ofReal_mul,
    pair_cast q 1 hq0 hq1 5 1 (by decide),
    pair_cast q 1 hq0 hq1 5 2 (by decide)]
  norm_num [pairC, U, residueProduct, mul_div_assoc]

private lemma fifth_root_nat (q : ℝ) (hq0 : 0 < q) :
    (rp q (1/5))^5 = q := by
  change (q ^ (1/5 : ℝ)) ^ (5 : ℕ) = q
  calc
    _ = q ^ ((1/5 : ℝ) * ((5 : ℕ) : ℝ)) :=
      (Real.rpow_mul_natCast hq0.le (1/5) 5).symm
    _ = q ^ (1 : ℝ) := congrArg (fun z : ℝ => q ^ z) (by norm_num)
    _ = q := Real.rpow_one q

private lemma rrProduct_sq_base (q : ℝ) (hq0 : 0 < q) :
    rrProduct (q^2) =
      (rp q (1/5))^2 * pairR q 1 10 2 / pairR q 1 10 4 := by
  have h1 : rp (q^2) (1/5) = rp q (2/5) := by
    change (q ^ (2 : ℕ)) ^ (1/5 : ℝ) = q ^ (2/5 : ℝ)
    calc
      _ = q ^ (((2 : ℕ) : ℝ) * (1/5 : ℝ)) :=
        (Real.rpow_natCast_mul hq0.le 2 (1/5)).symm
      _ = q ^ (2/5 : ℝ) := congrArg (fun z : ℝ => q ^ z) (by norm_num)
  have h2 : (rp q (1/5))^2 = rp q (2/5) := by
    change (q ^ (1/5 : ℝ)) ^ (2 : ℕ) = q ^ (2/5 : ℝ)
    calc
      _ = q ^ ((1/5 : ℝ) * ((2 : ℕ) : ℝ)) :=
        (Real.rpow_mul_natCast hq0.le (1/5) 2).symm
      _ = q ^ (2/5 : ℝ) := congrArg (fun z : ℝ => q ^ z) (by norm_num)
  unfold rrProduct
  rw [h1, ← h2]
  norm_num [pairR, ← pow_mul]

/-- The degree-two relation in its denominator-free form. -/
private lemma rrProduct_cross (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    rrProduct (q^2) * (1 - rrProduct q * (rrProduct (q^2))^2) =
      (rrProduct q)^2 * (1 + rrProduct q * (rrProduct (q^2))^2) := by
  let r := rp q (1/5)
  let A := pairR q 1 5 1
  let B := pairR q 1 5 2
  let C := pairR q 1 10 2
  let D := pairR q 1 10 4
  let E := pairR q 1 10 1
  let F := pairR q 1 10 3
  have hr : r^5 = q := fifth_root_nat q hq0
  have hB : B ≠ 0 :=
    (pair_pos q hq0 hq1 5 2 (by decide) (by decide)).ne'
  have hC : C ≠ 0 :=
    (pair_pos q hq0 hq1 10 2 (by decide) (by decide)).ne'
  have hD : D ≠ 0 :=
    (pair_pos q hq0 hq1 10 4 (by decide) (by decide)).ne'
  have hF : F ≠ 0 :=
    (pair_pos q hq0 hq1 10 3 (by decide) (by decide)).ne'
  have hA : A = E*D := pair5_split1 q hq0 hq1
  have hBF : B = C*F := pair5_split2 q hq0 hq1
  have hc : (F*D-q*E*C)*B^2*C = (F*D+q*E*C)*A^2*D :=
    real_cleared_certificate q hq0 hq1
  have h := RNotes.PartI.Chapter03.RRDegreeTwoLattice.degreeTwo_of_certificate
    q r A B C D E F hr hB hC hD hF hA hBF hc
  change (r^2*C/D)*(1-(r*A/B)*(r^2*C/D)^2) =
    (r*A/B)^2*(1+(r*A/B)*(r^2*C/D)^2) at h
  have hx : rrProduct q = r*A/B := rfl
  have hy : rrProduct (q^2) = r^2*C/D := rrProduct_sq_base q hq0
  rw [← hx, ← hy] at h
  exact h

/-- The real form of the Chapter 1 quintic product identity. -/
private lemma rrProduct_quintic (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    1 / (rrProduct q)^5 - (rrProduct q)^5 =
      11 + f q^6 / (q * f (q^5)^6) := by
  let r := rp q (1/5)
  have hr0 : 0 < r := Real.rpow_pos_of_pos hq0 _
  have hr1 : r < 1 := Real.rpow_lt_one hq0.le hq1 (by norm_num)
  have hr5 : r^5 = q := fifth_root_nat q hq0
  have hr25 : r^25 = q^5 := by
    calc
      r^25 = (r^5)^5 := by ring
      _ = q^5 := by rw [hr5]
  have hn : ‖(r : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] using hr1
  have hn0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have h5 : (r : ℂ)^5 = (q : ℂ) := by exact_mod_cast hr5
  have h25 : (r : ℂ)^25 = ((q^5 : ℝ) : ℂ) := by exact_mod_cast hr25
  have hq50 : 0 < q^5 := pow_pos hq0 _
  have hq51 : q^5 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have h := RNotes.PartI.Chapter02.RRQuinticProduct.rr_quintic_product_mul_pow
    (r : ℂ) hn hn0
  have hrr : (rrProduct q : ℂ) = (r : ℂ) * U (q : ℂ) :=
    rrProduct_cast q hq0 hq1
  rw [h5, h25, ← hrr, ← f_cast q hq0 hq1,
    ← f_cast (q^5) hq50 hq51] at h
  exact_mod_cast h

private lemma set1u_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < set1u q := by
  unfold set1u rp
  exact div_pos (f_pos q hq0 hq1)
    (mul_pos (Real.rpow_pos_of_pos hq0 _)
      (f_pos (q^5) (pow_pos hq0 _)
        (pow_lt_one₀ hq0.le hq1 (by decide))))

private lemma set1u_six (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (set1u q)^6 = 1 / (rrProduct q)^5 - (rrProduct q)^5 - 11 := by
  have hroot : (rp q (1/6))^6 = q := by
    change (q ^ (1/6 : ℝ)) ^ (6 : ℕ) = q
    calc
      _ = q ^ ((1/6 : ℝ) * ((6 : ℕ) : ℝ)) :=
        (Real.rpow_mul_natCast hq0.le (1/6) 6).symm
      _ = q ^ (1 : ℝ) := congrArg (fun z : ℝ => q ^ z) (by norm_num)
      _ = q := Real.rpow_one q
  have hs : (set1u q)^6 = f q^6 / (q * f (q^5)^6) := by
    unfold set1u
    rw [div_pow, mul_pow, hroot]
  rw [hs]
  linarith only [rrProduct_quintic q hq0 hq1]

private lemma set1v_two (q : ℝ) (hq0 : 0 < q) :
    set1v q 2 = set1u (q^2) := by
  have hr : rp (q^2) (1/6) = rp q (2/6) := by
    change (q ^ (2 : ℕ)) ^ (1/6 : ℝ) = q ^ (2/6 : ℝ)
    calc
      _ = q ^ (((2 : ℕ) : ℝ) * (1/6 : ℝ)) :=
        (Real.rpow_natCast_mul hq0.le 2 (1/6)).symm
      _ = q ^ (2/6 : ℝ) := congrArg (fun z : ℝ => q ^ z) (by norm_num)
  unfold set1v set1u
  rw [hr, show (q^2)^5 = q^(5*2) by ring] <;> norm_num

/-- The degree-two parameterization follows by division of the cross
identity, with positivity of both RR products. -/
private lemma rr_parameters (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hc : y*(1-x*y^2) = x^2*(1+x*y^2)) :
    let k := x*y^2
    0 < k ∧ k < 1 ∧
      x^5 = k*((1-k)/(1+k))^2 ∧
      y^5 = k^2*((1+k)/(1-k)) := by
  let k := x*y^2
  change 0 < k ∧ k < 1 ∧
    x^5 = k*((1-k)/(1+k))^2 ∧
    y^5 = k^2*((1+k)/(1-k))
  have hk0 : 0 < k := mul_pos hx (pow_pos hy _)
  have hrel : y*(1-k) = x^2*(1+k) := hc
  have hp : 0 < 1+k := by linarith
  have hk1 : k < 1 := by
    by_contra! hn
    have hbad : y*(1-k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hy.le (sub_nonpos.mpr hn)
    have hgood : 0 < x^2*(1+k) := mul_pos (pow_pos hx _) hp
    linarith only [hbad, hgood, hrel]
  have hm : 0 < 1-k := by linarith
  have hx2 : x^2 = y*((1-k)/(1+k)) := by
    rw [← mul_div_assoc]
    exact (eq_div_iff hp.ne').2 hrel.symm
  have hy1 : y = x^2*((1+k)/(1-k)) := by
    rw [← mul_div_assoc]
    exact (eq_div_iff hm.ne').2 hrel
  refine ⟨hk0, hk1, ?_, ?_⟩
  · calc
      x^5 = x*(x^2)^2 := by ring
      _ = x*(y*((1-k)/(1+k)))^2 := by rw [hx2]
      _ = k*((1-k)/(1+k))^2 := by dsimp [k]; ring
  · calc
      y^5 = y^4*y := by ring
      _ = y^4*(x^2*((1+k)/(1-k))) := by
        exact congrArg (fun z : ℝ => y^4*z) hy1
      _ = k^2*((1+k)/(1-k)) := by dsimp [k]; ring

private lemma cube_unique_pos (s t : ℝ) (hs : 0 < s)
    (hc : s^3 = t^3) : s = t := by
  have hf : (s-t)*(s^2+s*t+t^2) = 0 := by
    linear_combination hc
  have hp : 0 < s^2+s*t+t^2 := by
    nlinarith only [sq_nonneg (s+t), mul_pos hs hs, sq_nonneg t]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hp.ne')

/-- Factor both sixth powers, identify their positive product cube root,
and then recover the original rational equality. -/
private lemma eta_relation_of_parameters (a b k : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hk0 : 0 < k) (hk1 : k < 1)
    (hA : a^6 = 1/(k*((1-k)/(1+k))^2)-k*((1-k)/(1+k))^2-11)
    (hB : b^6 = 1/(k^2*((1+k)/(1-k)))-k^2*((1+k)/(1-k))-11) :
    a*b+5/(a*b) = (a/b)^3+(b/a)^3 := by
  have hm : 1-k ≠ 0 := by linarith
  have hp : 1+k ≠ 0 := by linarith
  have hratio : (1-k)/(1+k) ≠ 0 := div_ne_zero hm hp
  have hratio' : (1+k)/(1-k) ≠ 0 := div_ne_zero hp hm
  let c : ℝ := 1-4*k-k^2
  let d : ℝ := 1+k-k^2
  let t : ℝ := c*d/(k*(1-k)*(1+k))
  have hAf : a^6 = c^2*d/(k*(1-k)^2*(1+k)^2) := by
    rw [hA]
    dsimp [c,d]
    field_simp [hk0.ne', hm, hp, hratio] <;> ring
  have hBf : b^6 = c*d^2/(k^2*(1-k)*(1+k)) := by
    rw [hB]
    dsimp [c,d]
    field_simp [hk0.ne', hm, hp, hratio'] <;> ring
  have hprod : a^6*b^6 = t^3 := by
    rw [hAf, hBf]
    dsimp [t]
    field_simp [hk0.ne', hm, hp] <;> ring
  have hsum : a^6+b^6 = t^2+5*t := by
    rw [hAf, hBf]
    dsimp [t,c,d]
    field_simp [hk0.ne', hm, hp] <;> ring
  have hc : (a^2*b^2)^3 = t^3 := by
    calc
      _ = a^6*b^6 := by ring
      _ = t^3 := hprod
  have ht : a^2*b^2 = t :=
    cube_unique_pos _ _ (mul_pos (pow_pos ha _) (pow_pos hb _)) hc
  have heq : a^4*b^4+5*a^2*b^2 = a^6+b^6 := by
    calc
      _ = (a^2*b^2)^2+5*(a^2*b^2) := by ring
      _ = t^2+5*t := by rw [ht]
      _ = _ := hsum.symm
  calc
    a*b+5/(a*b) = (a^4*b^4+5*a^2*b^2)/(a^3*b^3) := by
      field_simp [ha.ne', hb.ne'] <;> ring
    _ = (a^6+b^6)/(a^3*b^3) := by rw [heq]
    _ = (a/b)^3+(b/a)^3 := by
      field_simp [ha.ne', hb.ne'] <;> ring

/-- Entry 17.2.1: `e17201` holds for all parameters. -/
theorem entry_17_2_1 (q : ℝ) : RNotes.PartI.Chapter17.e17201 q := by
  unfold e17201
  intro hq
  rcases hq with ⟨hq0, hq1⟩
  change set1u q * set1v q 2 + 5/(set1u q * set1v q 2) =
    (set1u q / set1v q 2)^3 + (set1v q 2 / set1u q)^3
  rw [set1v_two q hq0]
  have hq20 : 0 < q^2 := pow_pos hq0 _
  have hq21 : q^2 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  let x := rrProduct q
  let y := rrProduct (q^2)
  let k := x*y^2
  have hx : 0 < x := rrProduct_pos q hq0 hq1
  have hy : 0 < y := rrProduct_pos (q^2) hq20 hq21
  have hparam : 0 < k ∧ k < 1 ∧
      x^5 = k*((1-k)/(1+k))^2 ∧
      y^5 = k^2*((1+k)/(1-k)) :=
    rr_parameters x y hx hy (rrProduct_cross q hq0 hq1)
  rcases hparam with ⟨hk0, hk1, hU, hV⟩
  have hA := set1u_six q hq0 hq1
  have hB := set1u_six (q^2) hq20 hq21
  change (set1u q)^6 = 1/x^5-x^5-11 at hA
  change (set1u (q^2))^6 = 1/y^5-y^5-11 at hB
  rw [hU] at hA
  rw [hV] at hB
  exact eta_relation_of_parameters _ _ k
    (set1u_pos q hq0 hq1) (set1u_pos (q^2) hq20 hq21)
    hk0 hk1 hA hB

end RNotes.PartI.Chapter17.Entry_17_2_1


