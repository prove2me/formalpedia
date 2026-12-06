-- Prove2me | Definitions.hex_58.hex_85.Def_RNotes_PartI_Chapter03_RRDegreeTwoAnalytic
-- name    : RNotes_PartI_Chapter03_RRDegreeTwoAnalytic
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:15:44.317375+00:00
-- url     : https://prove2.me/theorems/5885f340-0ce3-5624-811e-01a5da6e60a5
-- title:
--   Lost Notebook formalization support module PartI.Chapter03.RRDegreeTwoAnalytic
-- statement:
--   Support module `RNotes.PartI.Chapter03.RRDegreeTwoAnalytic` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 27 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter03.RRDegreeTwoAnalytic of the rnote repository at 70aab5fc.

import Definitions.hex_ee.hex_08.Def_RNotes_PartI_Chapter03_RRDegreeTwoLattice
import Definitions.hex_cb.hex_ff.Def_RNotes_PartI_Chapter02_QPochRLemmas
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartI.Chapter03.RRDegreeTwoAnalytic

open RNotes
open RNotes.PartI.Chapter03.RRDegreeTwoLattice
open RNotes.PartI.Chapter02 (qPochR qPochR_multipliable qPochR_pos)
open scoped BigOperators

/-- This identifies the actual real tprod with the complex tprod. -/
theorem poch_cast (a b : ℝ) (hb : |b| < 1) :
    (qPochR a b : ℂ) =
      RNotes.qPochhammerInfinity (a : ℂ) (b : ℂ) := by
  have hr : HasProd (fun n : ℕ => 1-a*b^n) (qPochR a b) :=
    (qPochR_multipliable a b hb).hasProd
  have hc := hr.map Complex.ofRealHom Complex.continuous_ofReal
  have hc' : HasProd
      (RNotes.qPochhammerFactor (a : ℂ) (b : ℂ))
      (qPochR a b : ℂ) := by
    first | exact hc | (have hsimpa_aux := hc; simp [Function.comp_def, RNotes.qPochhammerFactor] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hc; simp [Function.comp_def, RNotes.qPochhammerFactor] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [Function.comp_def, RNotes.qPochhammerFactor] using hc
  exact hc'.tprod_eq.symm

private lemma abs_pow_lt (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) (hn : n ≠ 0) : |q^n| < 1 := by
  rw [abs_of_pos (pow_pos hq0 _)]
  exact pow_lt_one₀ hq0.le hq1 hn

private lemma norm_cast_pow_lt (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) (hn : n ≠ 0) : ‖(q : ℂ)^n‖ < 1 := by
  rw [← Complex.ofReal_pow, Complex.norm_real, Real.norm_eq_abs]
  exact abs_pow_lt q hq0 hq1 n hn

/-- General two-lane product, where s=1 means (1-q^j), and s=-1
means (1+q^j). This convention is opposite to the theta sign. -/
noncomputable def pairR (q s : ℝ) (N j : ℕ) : ℝ :=
  qPochR (s*q^j) (q^N) * qPochR (s*q^(N-j)) (q^N)

noncomputable def pairC (z s : ℂ) (N j : ℕ) : ℂ :=
  qPochhammerInfinity (s*z^j) (z^N) *
    qPochhammerInfinity (s*z^(N-j)) (z^N)

noncomputable def eR (q : ℝ) (N : ℕ) : ℝ :=
  qPochR (q^N) (q^N)

noncomputable def eC (z : ℂ) (N : ℕ) : ℂ :=
  qPochhammerInfinity (z^N) (z^N)

lemma pair_cast (q s : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (N j : ℕ) (hN : N ≠ 0) :
    (pairR q s N j : ℂ) = pairC (q : ℂ) (s : ℂ) N j := by
  unfold pairR pairC
  rw [Complex.ofReal_mul,
    poch_cast _ _ (abs_pow_lt q hq0 hq1 N hN),
    poch_cast _ _ (abs_pow_lt q hq0 hq1 N hN)]
  push_cast
  rfl

lemma e_cast (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (N : ℕ) (hN : N ≠ 0) :
    (eR q N : ℂ) = eC (q : ℂ) N := by
  unfold eR eC
  rw [poch_cast _ _ (abs_pow_lt q hq0 hq1 N hN)]
  push_cast
  rfl

lemma pair_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (N j : ℕ) (hj0 : 0 < j) (hjN : j < N) :
    0 < pairR q 1 N j := by
  have hN : N ≠ 0 := by omega
  have hj : j ≠ 0 := hj0.ne'
  have hNj : N-j ≠ 0 := by omega
  unfold pairR
  simp only [one_mul]
  exact mul_pos
    (qPochR_pos _ _ (abs_pow_lt q hq0 hq1 j hj)
      (abs_pow_lt q hq0 hq1 N hN))
    (qPochR_pos _ _ (abs_pow_lt q hq0 hq1 (N-j) hNj)
      (abs_pow_lt q hq0 hq1 N hN))

lemma e_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (N : ℕ) (hN : N ≠ 0) : 0 < eR q N :=
  qPochR_pos _ _ (abs_pow_lt q hq0 hq1 N hN)
    (abs_pow_lt q hq0 hq1 N hN)

/-! Identify the lattice's integer-power term with the actual
Ramanujan theta term, whose exponents are natural numbers. -/

private lemma signed_parameters_mul (z σ : ℂ)
    (hσ : σ = 1 ∨ σ = -1) (N j : ℕ) (hj : j ≤ N) :
    (σ*z^j)*(σ*z^(N-j)) = z^N := by
  have hs : σ^2 = 1 := by rcases hσ with h|h <;> rw [h] <;> norm_num
  calc
    _ = σ^2*(z^j*z^(N-j)) := by ring
    _ = z^N := by rw [hs, one_mul, ← pow_add, Nat.add_sub_of_le hj]

private lemma term_eq_ramanujan (z σ : ℂ) (hz : z ≠ 0)
    (hσ : σ = 1 ∨ σ = -1) (N j : ℕ) (hj : j ≤ N) (n : ℤ) :
    term z σ (N : ℤ) (j : ℤ) n =
      ramanujanThetaTerm (σ*z^j) (σ*z^(N-j)) n := by
  have hs0 : σ ≠ 0 := by rcases hσ with h|h <;> rw [h] <;> norm_num
  have hs2 : σ^2 = 1 := by rcases hσ with h|h <;> rw [h] <;> norm_num
  let a : ℤ := thetaForwardInteger n
  let b : ℤ := thetaBackwardInteger n
  have hab : a-b=n := thetaForwardInteger_sub_backwardInteger n
  have hs : σ^a*σ^b = σ^n := by
    rw [← zpow_add₀ hs0, show a+b=n+2*b by linarith,
      zpow_add₀ hs0, zpow_mul]
    have h2 : σ^(2:ℤ)=1 := (zpow_natCast σ 2).trans hs2
    rw [h2, one_zpow, mul_one]
  have hN : ((N-j : ℕ) : ℤ) = (N : ℤ)-(j : ℤ) :=
    Int.ofNat_sub hj
  have ha :
      (σ*z^j)^thetaForwardExponent n =
        σ^a*z^((j:ℤ)*a) := by
    calc
      _ = (σ*z^(j:ℤ))^a := by
        dsimp [a]
        rw [← zpow_natCast (σ*z^j), thetaForwardExponent_cast,
          zpow_natCast]
      _ = _ := by rw [mul_zpow, ← zpow_mul]
  have hb :
      (σ*z^(N-j))^thetaBackwardExponent n =
        σ^b*z^(((N:ℤ)-(j:ℤ))*b) := by
    calc
      _ = (σ*z^((N-j:ℕ):ℤ))^b := by
        dsimp [b]
        rw [← zpow_natCast (σ*z^(N-j)), thetaBackwardExponent_cast,
          zpow_natCast]
      _ = _ := by rw [hN, mul_zpow, ← zpow_mul]
  unfold ramanujanThetaTerm
  rw [ha,hb]
  calc
    term z σ (N:ℤ) (j:ℤ) n =
        (σ^a*σ^b) * z^((j:ℤ)*a+((N:ℤ)-(j:ℤ))*b) := by
      rw [hs]
      rfl
    _ = _ := by rw [zpow_add₀ hz]; ring

noncomputable def T (z σ : ℂ) (N j : ℕ) : ℂ :=
  ∑' n : ℤ, term z σ (N:ℤ) (j:ℤ) n

lemma term_summable (z σ : ℂ) (hz : z ≠ 0) (hzn : ‖z‖ < 1)
    (hσ : σ = 1 ∨ σ = -1) (N j : ℕ) (hN : N ≠ 0) (hj : j ≤ N) :
    Summable (term z σ (N:ℤ) (j:ℤ)) := by
  have hab : ‖(σ*z^j)*(σ*z^(N-j))‖ < 1 := by
    rw [signed_parameters_mul z σ hσ N j hj, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hzn hN
  have h := thetaSummable_of_norm_mul_lt_one
    (σ*z^j) (σ*z^(N-j)) hab
  unfold ThetaSummable at h
  exact h.congr (fun n => (term_eq_ramanujan z σ hz hσ N j hj n).symm)

/-- JTP with no omitted sign or Euler factor. -/
theorem T_product (z σ : ℂ) (hz : z ≠ 0) (hzn : ‖z‖ < 1)
    (hσ : σ = 1 ∨ σ = -1) (N j : ℕ) (hN : N ≠ 0) (hj : j ≤ N) :
    T z σ N j = eC z N * pairC z (-σ) N j := by
  have hs : σ ≠ 0 := by rcases hσ with h|h <;> rw [h] <;> norm_num
  have hab := signed_parameters_mul z σ hσ N j hj
  have hn : ‖(σ*z^j)*(σ*z^(N-j))‖ < 1 := by
    rw [hab, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hzn hN
  calc
    T z σ N j =
        ramanujanTheta (σ*z^j) (σ*z^(N-j)) := by
      unfold T ramanujanTheta
      exact tsum_congr (term_eq_ramanujan z σ hz hσ N j hj)
    _ = ramanujanThetaProduct (σ*z^j) (σ*z^(N-j)) :=
      ramanujanTheta_eq_thetaProduct _ _
        (mul_ne_zero hs (pow_ne_zero _ hz))
        (mul_ne_zero hs (pow_ne_zero _ hz)) hn
    _ = _ := by
      unfold ramanujanThetaProduct eC pairC
      rw [hab]
      simp only [neg_mul]
      ring

/-- Summed version of the existing evenTerm and oddTerm. -/
theorem theta_lattice (z σ : ℂ) (hz : z ≠ 0) (hzn : ‖z‖ < 1)
    (hσ : σ = 1 ∨ σ = -1) :
    T z σ 5 1 * T z (-σ) 5 2 =
      T z (-1) 10 3 * T z (-1) 10 4 +
        σ*z*(T z (-1) 10 8 * T z (-1) 10 9) := by
  classical
  have hns : -σ = 1 ∨ -σ = -1 := by
    rcases hσ with h|h <;> rw [h] <;> norm_num
  let f : ℤ → ℂ := term z σ 5 1
  let g : ℤ → ℂ := term z (-σ) 5 2
  let p : ℤ × ℤ → ℂ := fun x => f x.1*g x.2
  have hf : Summable f :=
    term_summable z σ hz hzn hσ 5 1 (by decide) (by decide)
  have hg : Summable g :=
    term_summable z (-σ) hz hzn hns 5 2 (by decide) (by decide)
  have hp : Summable p := summable_mul_of_summable_norm hf.norm hg.norm
  let p' : Fin 2 × ℤ × ℤ → ℂ := fun x => p (parityEquiv x)
  have hp' : Summable p' :=
    parityEquiv.summable_iff.mpr hp
  have hprod (j k : ℕ) (hj : j ≤ 10) (hk : k ≤ 10) :
      (∑' x : ℤ × ℤ,
          term z (-1) 10 (j:ℤ) x.1 *
          term z (-1) 10 (k:ℤ) x.2) =
        T z (-1) 10 j * T z (-1) 10 k := by
    have h1 := term_summable z (-1) hz hzn (Or.inr rfl)
      10 j (by decide) hj
    have h2 := term_summable z (-1) hz hzn (Or.inr rfl)
      10 k (by decide) hk
    exact (tsum_mul_tsum_of_summable_norm h1.norm h2.norm).symm
  have hEven : (∑' x : ℤ × ℤ, p' (0,x)) =
      T z (-1) 10 3 * T z (-1) 10 4 := by
    calc
      _ = ∑' x : ℤ × ℤ, term z (-1) 10 3 x.1 *
          term z (-1) 10 4 x.2 := by
        apply tsum_congr
        intro x
        simpa [p',p,f,g,parityEquiv] using
          evenTerm z σ hz hσ x.1 x.2
      _ = _ := hprod 3 4 (by decide) (by decide)
  have hOdd : (∑' x : ℤ × ℤ, p' (1,x)) =
      σ*z*(T z (-1) 10 8 * T z (-1) 10 9) := by
    calc
      _ = ∑' x : ℤ × ℤ, σ*z*(term z (-1) 10 8 x.1 *
          term z (-1) 10 9 x.2) := by
        apply tsum_congr
        intro x
        simpa [p',p,f,g,parityEquiv] using
          oddTerm z σ hz hσ x.1 x.2
      _ = _ := by
        rw [tsum_mul_left]
        exact congrArg (fun w : ℂ => σ*z*w)
          (hprod 8 9 (by decide) (by decide))
  calc
    T z σ 5 1 * T z (-σ) 5 2 =
        ∑' x : ℤ × ℤ, p x := hf.tsum_mul_tsum hg hp
    _ = ∑' x : Fin 2 × ℤ × ℤ, p' x :=
      (parityEquiv.tsum_eq p).symm
    _ = (∑' x : ℤ × ℤ, p' (0,x)) +
        (∑' x : ℤ × ℤ, p' (1,x)) := by
      rw [hp'.tsum_prod, tsum_fintype, Fin.sum_univ_two]
    _ = _ := by rw [hEven,hOdd]

lemma pairC_swap (z s : ℂ) (N j : ℕ) (hj : j ≤ N) :
    pairC z s N (N-j) = pairC z s N j := by
  unfold pairC
  rw [show N-(N-j)=j by omega, mul_comm]

/-- Complex product version of L, retaining the signs. -/
theorem latticeC (z σ : ℂ) (hz : z ≠ 0) (hzn : ‖z‖ < 1)
    (hσ : σ = 1 ∨ σ = -1) :
    eC z 5^2 * pairC z (-σ) 5 1 * pairC z σ 5 2 =
      eC z 10^2 *
        (pairC z 1 10 3 * pairC z 1 10 4 +
          σ*z*pairC z 1 10 1*pairC z 1 10 2) := by
  have hns : -σ = 1 ∨ -σ = -1 := by
    rcases hσ with h|h <;> rw [h] <;> norm_num
  have hl := theta_lattice z σ hz hzn hσ
  rw [T_product z σ hz hzn hσ 5 1 (by decide) (by decide),
      T_product z (-σ) hz hzn hns 5 2 (by decide) (by decide),
      T_product z (-1) hz hzn (Or.inr rfl) 10 3 (by decide) (by decide),
      T_product z (-1) hz hzn (Or.inr rfl) 10 4 (by decide) (by decide),
      T_product z (-1) hz hzn (Or.inr rfl) 10 8 (by decide) (by decide),
      T_product z (-1) hz hzn (Or.inr rfl) 10 9 (by decide) (by decide)] at hl
  simp only [neg_neg] at hl
  have h8 : pairC z 1 10 8 = pairC z 1 10 2 :=
    pairC_swap z 1 10 2 (by decide)
  have h9 : pairC z 1 10 9 = pairC z 1 10 1 :=
    pairC_swap z 1 10 1 (by decide)
  rw [h8,h9] at hl
  linear_combination hl

/-- The same identity over the exact real product qPochR. -/
theorem latticeR (q s : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hs : s = 1 ∨ s = -1) :
    eR q 5^2 * pairR q (-s) 5 1 * pairR q s 5 2 =
      eR q 10^2 *
        (pairR q 1 10 3 * pairR q 1 10 4 +
          s*q*pairR q 1 10 1*pairR q 1 10 2) := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hqn : ‖(q : ℂ)‖ < 1 := by
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq0] using hq1
  have hsC : (s:ℂ)=1 ∨ (s:ℂ)=-1 := by
    rcases hs with h|h <;> subst s <;> norm_num
  apply Complex.ofReal_injective
  push_cast
  -- Use the following explicitly specialized casts; this avoids
  -- attempting to simplify an infinite product term-by-term by simp.
  rw [e_cast q hq0 hq1 5 (by decide),
      e_cast q hq0 hq1 10 (by decide),
      pair_cast q (-s) hq0 hq1 5 1 (by decide),
      pair_cast q s hq0 hq1 5 2 (by decide),
      pair_cast q 1 hq0 hq1 10 3 (by decide),
      pair_cast q 1 hq0 hq1 10 4 (by decide),
      pair_cast q 1 hq0 hq1 10 1 (by decide),
      pair_cast q 1 hq0 hq1 10 2 (by decide)]
  push_cast
  exact latticeC (q:ℂ) (s:ℂ) hqC hqn hsC

/-! General real even/odd and opposite-sign splittings. -/

lemma poch_mul_neg (a b : ℝ) (hb : |b| < 1) :
    qPochR a b * qPochR (-a) b = qPochR (a^2) (b^2) := by
  have hb2 : |b^2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg b) hb (by decide)
  have hbC : ‖(b:ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hb
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, poch_cast _ _ hb, poch_cast _ _ hb,
    poch_cast _ _ hb2]
  push_cast
  exact qPochhammerInfinity_mul_neg (a:ℂ) (b:ℂ) hbC

lemma poch_even_odd (a b : ℝ) (hb : |b| < 1) :
    qPochR a b = qPochR a (b^2) * qPochR (a*b) (b^2) := by
  have hb2 : |b^2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg b) hb (by decide)
  have hbC : ‖(b:ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hb
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, poch_cast _ _ hb, poch_cast _ _ hb2,
    poch_cast _ _ hb2]
  push_cast
  exact qPochhammerInfinity_even_odd (a:ℂ) (b:ℂ) hbC

theorem pair5_mul_plus1 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    pairR q 1 5 1 * pairR q (-1) 5 1 = pairR q 1 10 2 := by
  have h := abs_pow_lt q hq0 hq1 5 (by decide)
  unfold pairR
  norm_num only [one_mul, neg_one_mul, pow_one,
    show (5:ℕ)-1=4 by decide, show (10:ℕ)-2=8 by decide]
  calc
    _ = (qPochR q (q^5)*qPochR (-q) (q^5)) *
        (qPochR (q^4) (q^5)*qPochR (-(q^4)) (q^5)) := by ring
    _ = _ := by
      rw [poch_mul_neg q (q^5) h, poch_mul_neg (q^4) (q^5) h]
      norm_num [← pow_mul]

theorem pair5_mul_plus2 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    pairR q 1 5 2 * pairR q (-1) 5 2 = pairR q 1 10 4 := by
  have h := abs_pow_lt q hq0 hq1 5 (by decide)
  unfold pairR
  norm_num only [one_mul, neg_one_mul,
    show (5:ℕ)-2=3 by decide, show (10:ℕ)-4=6 by decide]
  calc
    _ = (qPochR (q^2) (q^5)*qPochR (-(q^2)) (q^5)) *
        (qPochR (q^3) (q^5)*qPochR (-(q^3)) (q^5)) := by ring
    _ = _ := by
      rw [poch_mul_neg (q^2) (q^5) h, poch_mul_neg (q^3) (q^5) h]
      norm_num [← pow_mul]

theorem pair5_split1 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    pairR q 1 5 1 = pairR q 1 10 1 * pairR q 1 10 4 := by
  have h := abs_pow_lt q hq0 hq1 5 (by decide)
  unfold pairR
  norm_num only [one_mul,pow_one,
    show (5:ℕ)-1=4 by decide,show (10:ℕ)-1=9 by decide,
    show (10:ℕ)-4=6 by decide]
  rw [poch_even_odd q (q^5) h, poch_even_odd (q^4) (q^5) h]
  rw [show (q^5)^2=q^10 by ring,
    show q*q^5=q^6 by ring,show q^4*q^5=q^9 by ring]
  ring

theorem pair5_split2 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    pairR q 1 5 2 = pairR q 1 10 2 * pairR q 1 10 3 := by
  have h := abs_pow_lt q hq0 hq1 5 (by decide)
  unfold pairR
  norm_num only [one_mul,
    show (5:ℕ)-2=3 by decide,show (10:ℕ)-2=8 by decide,
    show (10:ℕ)-3=7 by decide]
  rw [poch_even_odd (q^2) (q^5) h, poch_even_odd (q^3) (q^5) h]
  rw [show (q^5)^2=q^10 by ring,
    show q^2*q^5=q^7 by ring,show q^3*q^5=q^8 by ring]
  ring

/-- This is the exact certificate used by the existing
degreeTwo_of_certificate; no division by A or B is postulated. -/
theorem real_cleared_certificate (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    let A := pairR q 1 5 1
    let B := pairR q 1 5 2
    let C := pairR q 1 10 2
    let D := pairR q 1 10 4
    let E := pairR q 1 10 1
    let F := pairR q 1 10 3
    (F*D-q*E*C)*B^2*C = (F*D+q*E*C)*A^2*D := by
  dsimp only
  have hminus := latticeR q (-1) hq0 hq1 (Or.inr rfl)
  have hplus := latticeR q 1 hq0 hq1 (Or.inl rfl)
  -- hminus has the negative odd branch and hplus the positive one.
  norm_num only [neg_neg,neg_one_mul] at hminus hplus
  apply clearedProductCertificate q
    (pairR q 1 5 1) (pairR q 1 5 2)
    (pairR q 1 10 2) (pairR q 1 10 4)
    (pairR q 1 10 1) (pairR q 1 10 3)
    (pairR q (-1) 5 1) (pairR q (-1) 5 2)
    (eR q 5) (eR q 10)
    (pair_pos q hq0 hq1 5 1 (by decide) (by decide)).ne'
    (pair_pos q hq0 hq1 5 2 (by decide) (by decide)).ne'
    (e_pos q hq0 hq1 10 (by decide)).ne'
    (pair5_mul_plus1 q hq0 hq1)
    (pair5_mul_plus2 q hq0 hq1)
  · linear_combination hminus
  · linear_combination hplus

end RNotes.PartI.Chapter03.RRDegreeTwoAnalytic


