-- Prove2me | Definitions.hex_02.hex_44.Def_RNotes_PartI_Chapter18_Entry_18_2_7
-- name    : RNotes_PartI_Chapter18_Entry_18_2_7
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T15:28:46.167158+00:00
-- url     : https://prove2.me/theorems/02444002-053b-5c41-93bd-64332c56773f
-- title:
--   Lost Notebook formalization support module PartI.Chapter18.Entry_18_2_7
-- statement:
--   Support module `RNotes.PartI.Chapter18.Entry_18_2_7` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 28 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter18.Entry_18_2_7 of the rnote repository at 1c2af71d.

import Definitions.hex_8a.hex_aa.Def_RNotes_PartI_Chapter18_Statements
import Definitions.hex_89.hex_43.Def_RNotes_PartI_Chapter18_Entry_18_2_3
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 18.2.7

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 18.2.7.
The statement is the proposition `RNotes.PartI.Chapter18.entry07` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter18.Entry_18_2_7

open RNotes RNotes.PartI.Chapter18
open scoped BigOperators

private lemma diskSq (q : ℂ) (hq : ‖q‖ < 1) : ‖q^2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by decide)

private lemma thetaTermDiag (q : ℂ) (hq0 : q ≠ 0) (n : ℤ) :
    ramanujanThetaTerm q q n = q^(n^2) := by
  rw [thetaTerm_eq_jacobiTerm_of_sq q q q hq0 hq0 (by ring) n,
    div_self hq0, one_zpow, one_mul]

private lemma phiHasSum (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    HasSum (fun n : ℤ => q^(n^2)) (phi q) := by
  have hd : ‖q*q‖ < 1 := by
    rw [← pow_two]
    exact diskSq q hq
  have hs : Summable (ramanujanThetaTerm q q) :=
    thetaSummable_of_norm_mul_lt_one q q hd
  have he : (fun n : ℤ => q^(n^2)) = ramanujanThetaTerm q q :=
    funext (fun n => (thetaTermDiag q hq0 n).symm)
  unfold phi
  rw [he]
  exact hs.hasSum

private lemma phiProduct (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    phi q = qPochhammerInfinity (-q) (q^2)^2 *
      qPochhammerInfinity (q^2) (q^2) := by
  have he : phi q = ramanujanTheta q q := by
    unfold phi ramanujanTheta
    exact tsum_congr (fun n => (thetaTermDiag q hq0 n).symm)
  have hd : ‖q*q‖ < 1 := by
    rw [← pow_two]
    exact diskSq q hq
  rw [he, ramanujanTheta_eq_thetaProduct q q hq0 hq0 hd,
    ramanujanThetaProduct, show q*q=q^2 by ring]
  ring

private lemma psiProduct (q : ℂ) (hq : ‖q‖ < 1) :
    psi q = qPochhammerInfinity (q^2) (q^2) *
      qPochhammerInfinity (-q) q := by
  change RNotes.PartII.Chapter01.Entry_1_6_6.psi q = _
  exact RNotes.PartII.Chapter01.Entry_1_6_6.psi_eq_gaussProduct q hq

private lemma psiDup (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    psi q^2 = phi q * psi (q^2) := by
  have hQ := diskSq q hq
  have hs : qPochhammerInfinity (-q) q =
      qPochhammerInfinity (-q) (q^2) *
        qPochhammerInfinity (-(q^2)) (q^2) := by
    simpa only [show (-q)*q=-(q^2) by ring] using
      qPochhammerInfinity_even_odd (-q) q hq
  rw [psiProduct q hq, phiProduct q hq hq0, psiProduct (q^2) hQ,
    hs, ← qPochhammerInfinity_mul_neg (q^2) (q^2) hQ]
  ring

private lemma phiCross (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    phi q * phi (-q) = phi (-(q^2))^2 := by
  have hQ := diskSq q hq
  have hp : qPochhammerInfinity (-q) (q^2) *
      qPochhammerInfinity q (q^2) =
        qPochhammerInfinity (q^2) ((q^2)^2) := by
    rw [mul_comm]
    exact qPochhammerInfinity_mul_neg q (q^2) hQ
  have he : qPochhammerInfinity (q^2) (q^2) =
      qPochhammerInfinity (q^2) ((q^2)^2) *
        qPochhammerInfinity ((q^2)^2) ((q^2)^2) := by
    have h := qPochhammerInfinity_even_odd (q^2) (q^2) hQ
    rw [← pow_two (q^2)] at h
    exact h
  rw [phiProduct q hq hq0,
    phiProduct (-q) (by simpa only [norm_neg] using hq) (neg_ne_zero.mpr hq0),
    phiProduct (-(q^2)) (by simpa only [norm_neg] using hQ)
      (neg_ne_zero.mpr (pow_ne_zero 2 hq0))]
  simp only [neg_neg, neg_sq]
  calc
    _ = (qPochhammerInfinity (-q) (q^2) *
          qPochhammerInfinity q (q^2))^2 *
          qPochhammerInfinity (q^2) (q^2)^2 := by ring
    _ = _ := by rw [hp, he]; ring

private lemma minusOneProduct (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity (-1) q = 2 * qPochhammerInfinity (-q) q := by
  have h := qPochhammerInfinity_one_step (-1) q hq
  simp only [neg_one_mul, sub_neg_eq_add] at h
  rw [show (1 : ℂ)+1=2 by norm_num] at h
  exact h

/-- The bilateral series with exponent n(n+1) is twice the corresponding
unilateral triangular series. Use its direct theta product. -/
private lemma oddHasSum (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    HasSum (fun n : ℤ => q^(n^2+n)) (2*psi (q^2)) := by
  have hQ := diskSq q hq
  have hd : ‖q^2*(1:ℂ)‖ < 1 := by simpa only [mul_one] using hQ
  have hterm (n : ℤ) : ramanujanThetaTerm (q^2) 1 n = q^(n^2+n) := by
    rw [thetaTerm_eq_jacobiTerm_of_sq (q^2) 1 q (pow_ne_zero 2 hq0)
      one_ne_zero (by ring) n,
      show q^2/q=q by field_simp [hq0],
      ← zpow_add₀ hq0, add_comm n (n^2)]
  have hf : (fun n : ℤ => q^(n^2+n)) = ramanujanThetaTerm (q^2) 1 :=
    funext (fun n => (hterm n).symm)
  have hs : Summable (ramanujanThetaTerm (q^2) 1) :=
    thetaSummable_of_norm_mul_lt_one (q^2) 1 hd
  have hval : ramanujanTheta (q^2) 1 = 2*psi (q^2) := by
    rw [ramanujanTheta_eq_thetaProduct (q^2) 1 (pow_ne_zero 2 hq0)
      one_ne_zero hd, ramanujanThetaProduct, mul_one,
      minusOneProduct (q^2) hQ, psiProduct (q^2) hQ,
      ← qPochhammerInfinity_mul_neg (q^2) (q^2) hQ]
    ring
  rw [hf, ← hval]
  exact hs.hasSum

private def parityResidue (m n : ℤ) : Fin 2 :=
  ⟨Int.toNat ((m+n)%2), by
    have h0 : 0 ≤ (m+n)%2 := Int.emod_nonneg _ (by norm_num)
    have h2 : (m+n)%2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
    have hc := Int.toNat_of_nonneg h0
    omega⟩

/-- Parity dissection of the integer lattice, in the coordinates used for
theta duplication. -/
private def parityEquiv : (Fin 2 × ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.2.1+p.2.2+(p.1.val : ℤ), p.2.1-p.2.2)
  invFun p :=
    (parityResidue p.1 p.2, (p.1+p.2)/2, (p.1+p.2)/2-p.2)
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

private lemma pairHasSum {f g : ℤ → ℂ} {a b : ℂ}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun p : ℤ × ℤ => f p.1*g p.2) (a*b) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

private lemma sqZpow (q : ℂ) (n : ℤ) :
    (q^(2:ℕ))^n = q^((2:ℤ)*n) := by
  calc
    (q^(2:ℕ))^n = (q^((2:ℕ):ℤ))^n := by simp only [zpow_natCast]
    _ = q^((2:ℤ)*n) := by
      rw [zpow_mul]
      exact congrArg (fun k : ℤ => (q^k)^n)
        (by decide : ((2:ℕ):ℤ) = (2:ℤ))

private lemma evenGauss (q : ℂ) (hq0 : q ≠ 0) (u v : ℤ) :
    q^((u+v)^2)*q^((u-v)^2) =
      (q^2)^(u^2)*(q^2)^(v^2) := by
  rw [sqZpow, sqZpow, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
  congr 1 <;> ring

private lemma oddGauss (q : ℂ) (hq0 : q ≠ 0) (u v : ℤ) :
    q^((u+v+1)^2)*q^((u-v)^2) =
      q*((q^2)^(u^2+u)*(q^2)^(v^2+v)) := by
  calc
    _ = q^((u+v+1)^2+(u-v)^2) := (zpow_add₀ hq0 _ _).symm
    _ = q^(1+(2*(u^2+u)+2*(v^2+v))) := by
      congr 1 <;> ring
    _ = _ := by
      rw [zpow_add₀ hq0 1 (2*(u^2+u)+2*(v^2+v)), zpow_one,
        zpow_add₀ hq0 (2*(u^2+u)) (2*(v^2+v)), sqZpow, sqZpow]

/-- Keep the generic product-sum and parity reindexing proofs separate from
the concrete theta terms, to limit reducibility work during elaboration. -/
private lemma pairTsum {f g : ℤ → ℂ} {a b : ℂ}
    (hf : HasSum f a) (hg : HasSum g b) :
    (∑' p : ℤ × ℤ, f p.1*g p.2) = a*b :=
  (pairHasSum hf hg).tsum_eq

private lemma parityTsum (f : ℤ × ℤ → ℂ) (hf : Summable f) :
    (∑' p : ℤ × ℤ, f p) =
      (∑' p : ℤ × ℤ, f (parityEquiv (0,p))) +
        (∑' p : ℤ × ℤ, f (parityEquiv (1,p))) := by
  let g : Fin 2 × ℤ × ℤ → ℂ := fun p => f (parityEquiv p)
  have hg : Summable g := (parityEquiv.summable_iff (f := f)).mpr hf
  calc
    _ = ∑' p : Fin 2 × ℤ × ℤ, g p := (parityEquiv.tsum_eq f).symm
    _ = (∑' p : ℤ × ℤ, g (0,p)) + (∑' p : ℤ × ℤ, g (1,p)) := by
      rw [hg.tsum_prod, tsum_fintype, Fin.sum_univ_two]
    _ = _ := rfl

set_option maxHeartbeats 2000000 in
/-- The duplication argument with all functions and their sums abstract.
In particular, no unification or ring normalization here needs to unfold
the concrete theta series. -/
private lemma parityDupFromSums (f g h : ℤ → ℂ) (a b c t : ℂ)
    (hf : HasSum f a) (hg : HasSum g b) (hh : HasSum h (2*c))
    (he : ∀ u v : ℤ, f (u+v)*f (u-v) = g u*g v)
    (ho : ∀ u v : ℤ, f (u+v+1)*f (u-v) = t*(h u*h v)) :
    a^2 = b^2 + 4*t*c^2 := by
  let w : ℤ × ℤ → ℂ := fun p => f p.1*f p.2
  have hw : HasSum w (a*a) :=
    pairHasSum (f := f) (g := f) (a := a) (b := a) hf hf
  have hsplit : (∑' p : ℤ × ℤ, w p) =
      (∑' p : ℤ × ℤ, w (parityEquiv (0,p))) +
      (∑' p : ℤ × ℤ, w (parityEquiv (1,p))) :=
    parityTsum w hw.summable
  have hEven : (∑' p : ℤ × ℤ, w (parityEquiv (0,p))) = b*b := by
    calc
      _ = ∑' p : ℤ × ℤ, (g p.1*g p.2) := by
        apply tsum_congr
        rintro ⟨u,v⟩
        change f (u+v+0)*f (u-v) = g u*g v
        simpa only [add_zero] using he u v
      _ = b*b := pairTsum (f := g) (g := g) (a := b) (b := b) hg hg
  have hOdd : (∑' p : ℤ × ℤ, w (parityEquiv (1,p))) = t*((2*c)*(2*c)) := by
    calc
      _ = ∑' p : ℤ × ℤ, (t*(h p.1*h p.2)) := by
        apply tsum_congr
        rintro ⟨u,v⟩
        change f (u+v+1)*f (u-v) = t*(h u*h v)
        exact ho u v
      _ = t*(∑' p : ℤ × ℤ, (h p.1*h p.2)) := tsum_mul_left
      _ = t*((2*c)*(2*c)) :=
        congrArg (fun s : ℂ => t*s)
          (pairTsum (f := h) (g := h) (a := 2*c) (b := 2*c) hh hh)
  calc
    a^2 = a*a := pow_two a
    _ = ∑' p : ℤ × ℤ, w p := hw.tsum_eq.symm
    _ = (∑' p : ℤ × ℤ, w (parityEquiv (0,p))) +
        (∑' p : ℤ × ℤ, w (parityEquiv (1,p))) := hsplit
    _ = b*b + t*((2*c)*(2*c)) :=
      congrArg₂ (fun x y : ℂ => x+y) hEven hOdd
    _ = b^2 + 4*t*c^2 := by ring

set_option maxHeartbeats 2000000 in
private lemma phiDup (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    phi q^2 = phi (q^2)^2 + 4*q*psi ((q^2)^2)^2 := by
  have hQ : ‖q^2‖ < 1 := diskSq q hq
  have hQ0 : q^2 ≠ 0 := pow_ne_zero 2 hq0
  exact parityDupFromSums
    (fun n : ℤ => q^(n^2))
    (fun n : ℤ => (q^2)^(n^2))
    (fun n : ℤ => (q^2)^(n^2+n))
    (phi q) (phi (q^2)) (psi ((q^2)^2)) q
    (phiHasSum q hq hq0)
    (phiHasSum (q^2) hQ hQ0)
    (oddHasSum (q^2) hQ hQ0)
    (evenGauss q hq0)
    (oddGauss q hq0)

private lemma thetaDifference (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    phi q^8 - phi (-(q^2))^8 = 16*q*psi q^8 := by
  have hQ := diskSq q hq
  have hQ0 : q^2 ≠ 0 := pow_ne_zero 2 hq0
  have ha := phiDup q hq hq0
  have hb := phiDup (-q) (by simpa only [norm_neg] using hq)
    (neg_ne_zero.mpr hq0)
  simp only [neg_sq] at hb
  have hquart : phi q^4 - phi (-q)^4 = 16*q*psi (q^2)^4 := by
    calc
      _ = (phi q^2)^2 - (phi (-q)^2)^2 := by ring
      _ = 16*q*(phi (q^2)*psi ((q^2)^2))^2 := by
        rw [ha,hb]
        ring
      _ = _ := by rw [← psiDup (q^2) hQ hQ0]; ring
  have hc := phiCross q hq hq0
  calc
    _ = phi q^4*(phi q^4-phi (-q)^4) := by
      rw [show phi (-(q^2))^8 = (phi (-(q^2))^2)^4 by ring, ← hc]
      ring
    _ = 16*q*(phi q*psi (q^2))^4 := by rw [hquart]; ring
    _ = _ := by rw [← psiDup q hq hq0]; ring

private noncomputable def term (z Q : ℂ) (n : ℕ) : ℂ :=
  ((n+1 : ℕ) : ℂ)^3*z^(n+1)/(1-Q^(n+1))

private lemma denLower (Q : ℂ) (hQ : ‖Q‖ < 1) (n : ℕ) :
    1-‖Q‖ ≤ ‖1-Q^(n+1)‖ := by
  have hpow : ‖Q‖^(n+1) ≤ ‖Q‖ := by
    rw [pow_succ]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hQ.le)
  have h := norm_sub_norm_le (1:ℂ) (Q^(n+1))
  rw [norm_one,norm_pow] at h
  linarith

private lemma denNe (Q : ℂ) (hQ : ‖Q‖ < 1) (n : ℕ) :
    1-Q^(n+1) ≠ 0 :=
  norm_pos_iff.mp ((sub_pos.mpr hQ).trans_le (denLower Q hQ n))

private lemma termSummable (z Q : ℂ) (hz : ‖z‖ < 1) (hQ : ‖Q‖ < 1) :
    Summable (term z Q) := by
  have hg : Summable (fun n : ℕ => (n : ℝ)^3*‖z‖^n) :=
    summable_pow_mul_geometric_of_norm_lt_one 3
      (by simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)] using hz)
  have hs : Summable (fun n : ℕ => ((n+1 : ℕ) : ℝ)^3*‖z‖^(n+1)) :=
    hg.comp_injective (show Function.Injective (fun n : ℕ => n+1) from
      fun _ _ h => Nat.add_right_cancel h)
  have hm : Summable (fun n : ℕ =>
      ((n+1 : ℕ) : ℝ)^3*‖z‖^(n+1)/(1-‖Q‖)) := by
    simpa only [div_eq_mul_inv] using hs.mul_right (1-‖Q‖)⁻¹
  apply hm.of_norm_bounded
  intro n
  unfold term
  rw [norm_div,norm_mul,norm_pow,Complex.norm_natCast,norm_pow]
  exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hQ)
    (denLower Q hQ n)

private lemma termDifference (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    term q (-q) n - term (-(q^2)) (q^2) n = term q (q^2) n := by
  have hQ := diskSq q hq
  have hn : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
  have hm : (-(q^2))^(n+1) = q^(n+1)*(-q)^(n+1) := by
    rw [show -(q^2)=q*(-q) by ring,mul_pow]
  have hs : (q^2)^(n+1) = ((-q)^(n+1))^2 := by
    calc
      _ = ((-q)^2)^(n+1) := by rw [neg_sq]
      _ = _ := by
        rw [← pow_mul (-q) 2 (n+1), ← pow_mul (-q) (n+1) 2,
          Nat.mul_comm 2 (n+1)]
  have hd := denNe (-q) hn n
  have hd2 : 1-((-q)^(n+1))^2 ≠ 0 := by
    rw [← hs]
    exact denNe (q^2) hQ n
  unfold term
  rw [hm,hs]
  field_simp [hd,hd2] <;> ring

private lemma lambertDifference (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, term q (-q) n) -
      (∑' n : ℕ, term (-(q^2)) (q^2) n) =
        (∑' n : ℕ, term q (q^2) n) := by
  have hQ := diskSq q hq
  have h1 := termSummable q (-q) hq (by simpa only [norm_neg] using hq)
  have h2 := termSummable (-(q^2)) (q^2)
    (by simpa only [norm_neg] using hQ) hQ
  rw [← h1.tsum_sub h2]
  exact tsum_congr (termDifference q hq)

private lemma eightSquares (q : ℂ) (hq : ‖q‖ < 1) :
    phi q^8 = 1+16*(∑' n : ℕ, term q (-q) n) := by
  have h := RNotes.PartI.Chapter18.Entry_18_2_3.entry_18_2_3 q hq
  change phi q^8 = 1+16*(∑' n : ℕ, (n+1 : ℕ)^3*q^(n+1)/
    (1-(-q)^(n+1))) at h
  have he : (∑' n : ℕ, (n+1 : ℕ)^3*q^(n+1)/(1-(-q)^(n+1))) =
      (∑' n : ℕ, term q (-q) n) := by
    apply tsum_congr
    intro n
    unfold term
    push_cast <;> ring
  rw [he] at h
  exact h

/-- Entry 18.2.7: `entry07` holds for all parameters. -/
theorem entry_18_2_7 (q : ℂ) : RNotes.PartI.Chapter18.entry07 q := by
  intro hq
  change ‖q‖ < 1 at hq
  change q*psi q^8 = ∑' n : ℕ, ((n+1 : ℕ)^3*q^(n+1)/
    (1-q^(2*(n+1))))
  by_cases hq0 : q=0
  · subst q
    simp [pow_succ]
  · have hQ := diskSq q hq
    have h1 := eightSquares q hq
    have h2 := eightSquares (-(q^2)) (by simpa only [norm_neg] using hQ)
    rw [neg_neg] at h2
    have hd := lambertDifference q hq
    have ht := thetaDifference q hq hq0
    have he : (∑' n : ℕ, term q (q^2) n) =
        (∑' n : ℕ, ((n+1 : ℕ)^3*q^(n+1)/(1-q^(2*(n+1))))) := by
      apply tsum_congr
      intro n
      unfold term
      rw [pow_mul q 2 (n+1)] <;> push_cast <;> ring
    have hdiff : phi q^8 - phi (-(q^2))^8 =
        16*(∑' n : ℕ, term q (q^2) n) := by
      rw [h1,h2,← hd]
      ring
    rw [ht] at hdiff
    rw [← he]
    linear_combination (1/16:ℂ)*hdiff

end RNotes.PartI.Chapter18.Entry_18_2_7


