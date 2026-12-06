-- Prove2me | Definitions.hex_b3.hex_e7.Def_RNotes_PartI_Chapter18_Entry_18_2_13
-- name    : RNotes_PartI_Chapter18_Entry_18_2_13
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:52:18.195657+00:00
-- url     : https://prove2.me/theorems/b3e7112b-414b-5ad6-a45d-7debafa423b1
-- title:
--   Lost Notebook formalization support module PartI.Chapter18.Entry_18_2_13
-- statement:
--   Support module `RNotes.PartI.Chapter18.Entry_18_2_13` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 50 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter18.Entry_18_2_13 of the rnote repository at 10f18208.

import Definitions.hex_8a.hex_aa.Def_RNotes_PartI_Chapter18_Statements
import Definitions.hex_ee.hex_08.Def_RNotes_PartI_Chapter03_RRDegreeTwoLattice
import Definitions.hex_20.hex_96.Def_RNotes_PartI_Chapter01_ThetaGaloisShift
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
import Definitions.hex_81.hex_fc.Def_RNotes_PartIII_Chapter04_Entry_4_2_2
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 18.2.13

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 18.2.13.
The statement is the proposition `RNotes.PartI.Chapter18.entry13` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter18.Entry_18_2_13

open RNotes RNotes.PartI.Chapter18 Filter
open scoped Topology BigOperators
open RNotes.PartI.Chapter03.RRDegreeTwoLattice (parityEquiv)

/-! The parity-reindexing portion is adapted from the pinned
Chapter03/RRDegreeThreeTheta source, without importing its invalid scalar
determinant interfaces. The additions below use the genuine alternating
rank-two determinant and two explicit Plücker specializations. -/

private noncomputable abbrev qp (z Q : ℂ) : ℂ := qPochhammerInfinity z Q

private noncomputable def P (Q z : ℂ) : ℂ := qp z Q * qp (Q/z) Q

private noncomputable def jt (Q z : ℂ) (n : ℤ) : ℂ :=
  (-z)^n * Q^(thetaBackwardInteger n)

private noncomputable def J (Q z : ℂ) : ℂ := ∑' n : ℤ, jt Q z n

private theorem powDisk (Q : ℂ) (hQ : ‖Q‖ < 1)
    (k : ℕ) (hk : k ≠ 0) : ‖Q^k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg Q) hQ hk

private theorem jt_eq (Q z : ℂ) (hz : z ≠ 0) (n : ℤ) :
    ramanujanThetaTerm (-z) (-(Q/z)) n = jt Q z n := by
  have h1 : (-z)^thetaForwardExponent n =
      (-z)^thetaForwardInteger n := by
    rw [← zpow_natCast, thetaForwardExponent_cast]
  have h2 : (-(Q/z))^thetaBackwardExponent n =
      (-(Q/z))^thetaBackwardInteger n := by
    rw [← zpow_natCast, thetaBackwardExponent_cast]
  unfold ramanujanThetaTerm jt
  rw [h1,h2, show -(Q/z) = Q/(-z) by ring, div_zpow]
  calc
    _ = ((-z)^thetaForwardInteger n /
          (-z)^thetaBackwardInteger n)*Q^thetaBackwardInteger n := by ring
    _ = _ := by
      rw [← zpow_sub₀ (neg_ne_zero.mpr hz),
        thetaForwardInteger_sub_backwardInteger]

private theorem thetaArgs (Q z : ℂ) (hz : z ≠ 0) :
    (-z)*(-(Q/z)) = Q := by field_simp [hz] <;> ring

private theorem jt_summable (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : z ≠ 0) :
    Summable (jt Q z) := by
  have hd : ‖(-z)*(-(Q/z))‖ < 1 := by rwa [thetaArgs Q z hz]
  have hs := thetaSummable_of_norm_mul_lt_one (-z) (-(Q/z)) hd
  change Summable (ramanujanThetaTerm (-z) (-(Q/z))) at hs
  exact hs.congr (fun n => jt_eq Q z hz n)

private theorem J_eq_P (Q z : ℂ) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1)
    (hz : z ≠ 0) : J Q z = P Q z * eulerFunction Q := by
  have hd : ‖(-z)*(-(Q/z))‖ < 1 := by rwa [thetaArgs Q z hz]
  have hJ : J Q z = ramanujanTheta (-z) (-(Q/z)) := by
    unfold J ramanujanTheta
    exact tsum_congr (fun n => (jt_eq Q z hz n).symm)
  rw [hJ,ramanujanTheta_eq_thetaProduct _ _ (neg_ne_zero.mpr hz)
      (neg_ne_zero.mpr (div_ne_zero hQ0 hz)) hd,
    ramanujanThetaProduct, thetaArgs Q z hz]
  simp only [neg_neg,P,eulerFunction]

private theorem pairSummable {ι κ : Type*} {f : ι → ℂ} {g : κ → ℂ}
    (hf : Summable f) (hg : Summable g) :
    Summable (fun p : ι × κ => f p.1*g p.2) := by
  have hm := hf.norm.mul_of_nonneg hg.norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  exact hm.of_norm_bounded (fun p => by rw [norm_mul])

private theorem pairTsum {ι κ : Type*} {f : ι → ℂ} {g : κ → ℂ}
    (hf : Summable f) (hg : Summable g) :
    (∑' p : ι × κ, f p.1*g p.2) =
      (∑' i, f i)*(∑' j, g j) := by
  calc
    _ = ∑' i : ι, ∑' j : κ, f i*g j := (pairSummable hf hg).tsum_prod
    _ = ∑' i : ι, f i*(∑' j, g j) := by
      apply tsum_congr
      intro i
      rw [tsum_mul_left]
    _ = _ := by rw [tsum_mul_right]

private theorem jt_pair (Q a c : ℂ) (hQ0 : Q ≠ 0)
    (ha : a ≠ 0) (hc : c ≠ 0) (m n : ℤ) :
    jt Q (a*c) m * jt Q (a/c) n =
      (-1:ℂ)^(m+n)*a^(m+n)*c^(m-n)*
        Q^(thetaBackwardInteger m+thetaBackwardInteger n) := by
  unfold jt
  rw [show -(a*c)=(-1:ℂ)*a*c by ring,
      show -(a/c)=((-1:ℂ)*a)/c by ring,
      mul_zpow, mul_zpow, div_zpow, mul_zpow]
  calc
    _ = ((-1:ℂ)^m*(-1:ℂ)^n)*(a^m*a^n)*(c^m/c^n)*
          (Q^thetaBackwardInteger m*Q^thetaBackwardInteger n) := by ring
    _ = _ := by
      rw [← zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0),
        ← zpow_add₀ ha, ← zpow_sub₀ hc, ← zpow_add₀ hQ0]

private theorem zpow_sq (z : ℂ) (n : ℤ) :
    (z^2)^n = z^(2*n) := by
  simp only [zpow_mul, zpow_two, pow_two]

private theorem jt_scaled (Q a : ℂ) (hQ0 : Q ≠ 0) (k n : ℤ) :
    jt (Q^2) (-(Q^k*a^2)) n =
      a^(2*n)*Q^(k*n+2*thetaBackwardInteger n) := by
  unfold jt
  rw [neg_neg,mul_zpow,← zpow_mul,zpow_sq,zpow_sq,zpow_add₀ hQ0]
  ring

private theorem jt_even (Q a c : ℂ) (hQ0 : Q ≠ 0)
    (ha : a ≠ 0) (hc : c ≠ 0) (s t : ℤ) :
    jt Q (a*c) (s+t) * jt Q (a/c) (s-t) =
      jt (Q^2) (-a^2) s * jt (Q^2) (-(Q*c^2)) t := by
  have he : thetaBackwardInteger (s+t)+thetaBackwardInteger (s-t) =
      2*thetaBackwardInteger s + (t+2*thetaBackwardInteger t) := by
    nlinarith only [two_mul_thetaBackwardInteger (s+t),
      two_mul_thetaBackwardInteger (s-t),
      two_mul_thetaBackwardInteger s,two_mul_thetaBackwardInteger t]
  have hsign : (-1:ℂ)^(2*s) = 1 := by rw [zpow_mul]; norm_num
  have hE : jt (Q^2) (-a^2) s =
      a^(2*s)*Q^(2*thetaBackwardInteger s) := by
    simpa only [zpow_zero,one_mul,zero_mul,zero_add] using jt_scaled Q a hQ0 0 s
  have hU : jt (Q^2) (-(Q*c^2)) t =
      c^(2*t)*Q^(t+2*thetaBackwardInteger t) := by
    simpa only [zpow_one,one_mul] using jt_scaled Q c hQ0 1 t
  rw [jt_pair Q a c hQ0 ha hc,
    show s+t+(s-t)=2*s by ring,
    show s+t-(s-t)=2*t by ring, hsign,he,hE,hU,zpow_add₀ hQ0]
  ring

private theorem jt_odd (Q a c : ℂ) (hQ0 : Q ≠ 0)
    (ha : a ≠ 0) (hc : c ≠ 0) (s t : ℤ) :
    jt Q (a*c) (s+t+1) * jt Q (a/c) (s-t) =
      -(a*c)*(jt (Q^2) (-(Q*a^2)) s *
        jt (Q^2) (-(Q^2*c^2)) t) := by
  have he : thetaBackwardInteger (s+t+1)+thetaBackwardInteger (s-t) =
      (s+2*thetaBackwardInteger s)+(2*t+2*thetaBackwardInteger t) := by
    nlinarith only [two_mul_thetaBackwardInteger (s+t+1),
      two_mul_thetaBackwardInteger (s-t),
      two_mul_thetaBackwardInteger s,two_mul_thetaBackwardInteger t]
  have hsign : (-1:ℂ)^(2*s+1) = -1 := by
    rw [zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0),zpow_mul]
    norm_num
  have hU : jt (Q^2) (-(Q*a^2)) s =
      a^(2*s)*Q^(s+2*thetaBackwardInteger s) := by
    simpa only [zpow_one,one_mul] using jt_scaled Q a hQ0 1 s
  have hV : jt (Q^2) (-(Q^2*c^2)) t =
      c^(2*t)*Q^(2*t+2*thetaBackwardInteger t) := by
    simpa only [zpow_two, pow_two] using jt_scaled Q c hQ0 2 t
  rw [jt_pair Q a c hQ0 ha hc,
    show s+t+1+(s-t)=2*s+1 by ring,
    show s+t+1-(s-t)=2*t+1 by ring,hsign,he,hU,hV,
    zpow_add₀ ha,zpow_add₀ hc,zpow_add₀ hQ0]
  simp only [zpow_one]
  ring

private theorem J_pair_parity (Q a c : ℂ) (hQ0 : Q ≠ 0)
    (hQ : ‖Q‖ < 1) (ha : a ≠ 0) (hc : c ≠ 0) :
    J Q (a*c)*J Q (a/c) =
      J (Q^2) (-a^2)*J (Q^2) (-(Q*c^2)) -
      (a*c)*(J (Q^2) (-(Q*a^2))*J (Q^2) (-(Q^2*c^2))) := by
  let f : ℤ × ℤ → ℂ := fun p => jt Q (a*c) p.1*jt Q (a/c) p.2
  have hf1 := jt_summable Q (a*c) hQ (mul_ne_zero ha hc)
  have hf2 := jt_summable Q (a/c) hQ (div_ne_zero ha hc)
  have hf : Summable f := pairSummable hf1 hf2
  have hcomp : Summable (fun p : Fin 2 × ℤ × ℤ => f (parityEquiv p)) :=
    (parityEquiv.summable_iff (f := f)).mpr hf
  have hQ2 := powDisk Q hQ 2 (by decide)
  have he1 := jt_summable (Q^2) (-a^2) hQ2
    (neg_ne_zero.mpr (pow_ne_zero 2 ha))
  have he2 := jt_summable (Q^2) (-(Q*c^2)) hQ2
    (neg_ne_zero.mpr (mul_ne_zero hQ0 (pow_ne_zero 2 hc)))
  have ho1 := jt_summable (Q^2) (-(Q*a^2)) hQ2
    (neg_ne_zero.mpr (mul_ne_zero hQ0 (pow_ne_zero 2 ha)))
  have ho2 := jt_summable (Q^2) (-(Q^2*c^2)) hQ2
    (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hQ0) (pow_ne_zero 2 hc)))
  have h0 : (∑' p : ℤ×ℤ, f (parityEquiv (0,p))) =
      J (Q^2) (-a^2)*J (Q^2) (-(Q*c^2)) := by
    calc
      _ = ∑' p : ℤ×ℤ, jt (Q^2) (-a^2) p.1 *
          jt (Q^2) (-(Q*c^2)) p.2 := by
        apply tsum_congr
        intro p
        simpa [f,parityEquiv] using jt_even Q a c hQ0 ha hc p.1 p.2
      _ = _ := pairTsum he1 he2
  have h1 : (∑' p : ℤ×ℤ, f (parityEquiv (1,p))) =
      -(a*c)*(J (Q^2) (-(Q*a^2))*J (Q^2) (-(Q^2*c^2))) := by
    calc
      _ = ∑' p : ℤ×ℤ, -(a*c)*(jt (Q^2) (-(Q*a^2)) p.1 *
          jt (Q^2) (-(Q^2*c^2)) p.2) := by
        apply tsum_congr
        intro p
        simpa [f,parityEquiv] using jt_odd Q a c hQ0 ha hc p.1 p.2
      _ = _ := by rw [tsum_mul_left,pairTsum ho1 ho2]; rfl
  calc
    _ = ∑' p : ℤ×ℤ, f p := (pairTsum hf1 hf2).symm
    _ = ∑' p : Fin 2 × ℤ × ℤ, f (parityEquiv p) :=
      (parityEquiv.tsum_eq f).symm
    _ = ∑' i : Fin 2, ∑' p : ℤ×ℤ, f (parityEquiv (i,p)) :=
      hcomp.tsum_prod
    _ = _ := by rw [tsum_fintype,Fin.sum_univ_two,h0,h1]; ring

private theorem qp_head (z Q : ℂ) (hQ : ‖Q‖ < 1) :
    qp z Q = (1-z)*qp (z*Q) Q := by
  exact RNotes.qPochhammerInfinity_one_step z Q hQ

private theorem P_reflect (Q z : ℂ) (hQ0 : Q ≠ 0) (hz : z ≠ 0) :
    P Q (Q/z) = P Q z := by
  unfold P
  rw [show Q/(Q/z)=z by field_simp [hQ0,hz] <;> ring]
  ring

private theorem P_shift (Q z : ℂ) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1)
    (hz : z ≠ 0) : P Q (Q*z) = -P Q z/z := by
  unfold P
  rw [show Q/(Q*z)=1/z by field_simp [hQ0,hz],
    qp_head (1/z) Q hQ, qp_head z Q hQ,
    show (1/z)*Q=Q/z by ring, show Q*z=z*Q by ring]
  field_simp [hz] <;> ring

/-- The actual two-dimensional determinant, not the scalar product formula. -/
private theorem J_add4 (Q a b c d : ℂ) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    J Q (a*c)*J Q (a/c)*J Q (b*d)*J Q (b/d) -
      J Q (a*d)*J Q (a/d)*J Q (b*c)*J Q (b/c) =
      (b/c)*J Q (a*b)*J Q (a/b)*J Q (c*d)*J Q (c/d) := by
  have hQ2 := powDisk Q hQ 2 (by decide)
  have hQ20 := pow_ne_zero 2 hQ0
  have hshift (z : ℂ) (hz : z ≠ 0) :
      J (Q^2) (-(Q^2*z^2)) = J (Q^2) (-z^2)/z^2 := by
    have hz2 : -z^2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hz)
    have harg : -(Q^2*z^2) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero hQ20 (pow_ne_zero 2 hz))
    have hs := P_shift (Q^2) (-z^2) hQ20 hQ2 hz2
    rw [show Q^2*(-z^2)=-(Q^2*z^2) by ring] at hs
    rw [J_eq_P (Q^2) (-(Q^2*z^2)) hQ20 hQ2 harg,
      J_eq_P (Q^2) (-z^2) hQ20 hQ2 hz2, hs]
    field_simp [hz] <;> ring
  let U : ℂ → ℂ := fun z => J (Q^2) (-z^2)
  let V : ℂ → ℂ := fun z => z*J (Q^2) (-(Q*z^2))
  have hdet (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
      J Q (x*y)*J Q (x/y) = (U x*V y-V x*U y)/y := by
    rw [J_pair_parity Q x y hQ0 hQ hx hy, hshift y hy]
    dsimp only [U,V]
    field_simp [hy] <;> ring
  calc
    _ = (J Q (a*c)*J Q (a/c))*(J Q (b*d)*J Q (b/d)) -
        (J Q (a*d)*J Q (a/d))*(J Q (b*c)*J Q (b/c)) := by ring
    _ = (b/c)*(J Q (a*b)*J Q (a/b))*(J Q (c*d)*J Q (c/d)) := by
      rw [hdet a c ha hc,hdet b d hb hd,hdet a d ha hd,
        hdet b c hb hc,hdet a b ha hb,hdet c d hc hd]
      field_simp [hb,hc,hd] <;> ring
    _ = _ := by ring

private theorem P_add4 (Q a b c d : ℂ) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    P Q (a*c)*P Q (a/c)*P Q (b*d)*P Q (b/d) -
      P Q (a*d)*P Q (a/d)*P Q (b*c)*P Q (b/c) =
      (b/c)*P Q (a*b)*P Q (a/b)*P Q (c*d)*P Q (c/d) := by
  have h := J_add4 Q a b c d hQ0 hQ ha hb hc hd
  rw [J_eq_P Q (a*c) hQ0 hQ (mul_ne_zero ha hc),
      J_eq_P Q (a/c) hQ0 hQ (div_ne_zero ha hc),
      J_eq_P Q (b*d) hQ0 hQ (mul_ne_zero hb hd),
      J_eq_P Q (b/d) hQ0 hQ (div_ne_zero hb hd),
      J_eq_P Q (a*d) hQ0 hQ (mul_ne_zero ha hd),
      J_eq_P Q (a/d) hQ0 hQ (div_ne_zero ha hd),
      J_eq_P Q (b*c) hQ0 hQ (mul_ne_zero hb hc),
      J_eq_P Q (b/c) hQ0 hQ (div_ne_zero hb hc),
      J_eq_P Q (a*b) hQ0 hQ (mul_ne_zero ha hb),
      J_eq_P Q (a/b) hQ0 hQ (div_ne_zero ha hb),
      J_eq_P Q (c*d) hQ0 hQ (mul_ne_zero hc hd),
      J_eq_P Q (c/d) hQ0 hQ (div_ne_zero hc hd)] at h
  have hE : eulerFunction Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one Q Q hQ hQ
  apply mul_left_cancel₀ (pow_ne_zero 4 hE)
  linear_combination h

/-! ## Scalar and residue-class normalizations -/

private theorem pow_div (q : ℂ) (hq0 : q ≠ 0) (m n : ℕ) (hn : n ≤ m) :
    q^m/q^n = q^(m-n) := by
  apply (div_eq_iff (pow_ne_zero n hq0)).2
  rw [← pow_add, Nat.sub_add_cancel hn]

private theorem one_sub_pow (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) (hn : n ≠ 0) :
    1-q^n ≠ 0 := by
  intro h
  have hpow := powDisk q hq n hn
  have he : q^n = 1 := (sub_eq_zero.mp h).symm
  rw [he, norm_one] at hpow
  exact (lt_irrefl 1) hpow

private noncomputable def p (q : ℂ) (j : ℕ) : ℂ := P (q^14) (q^j)

private theorem p_eval (q : ℂ) (hq0 : q ≠ 0) (j : ℕ) (hj : j ≤ 14) :
    p q j = qp (q^j) (q^14)*qp (q^(14-j)) (q^14) := by
  unfold p P
  rw [pow_div q hq0 14 j hj]

private theorem p_reflect (q : ℂ) (hq0 : q ≠ 0) (j : ℕ) (hj : j ≤ 14) :
    p q (14-j) = p q j := by
  rw [p_eval q hq0 (14-j) (by omega), p_eval q hq0 j hj]
  rw [show 14-(14-j)=j by omega]
  ring

private theorem p_ne (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (j : ℕ) (hj : 0 < j) (hj' : j < 14) : p q j ≠ 0 := by
  rw [p_eval q hq0 j hj'.le]
  exact mul_ne_zero
    (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (powDisk q hq j (by omega)) (powDisk q hq 14 (by decide)))
    (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (powDisk q hq (14-j) (by omega)) (powDisk q hq 14 (by decide)))

/-- Two instances of the four-variable addition law, with the intermediate
monomial eliminated. All arguments are ordinary integral powers of q. -/
private theorem theta_relation (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (p q 5*p q 4*p q 6 + q*p q 3*p q 2*p q 6 -
      q^2*p q 1*p q 2*p q 4)*(p q 1*p q 3*p q 5) =
      (p q 2*p q 4*p q 6)^2 := by
  have h14 := powDisk q hq 14 (by decide)
  have h140 := pow_ne_zero 14 hq0
  have h8 : p q 8 = p q 6 := p_reflect q hq0 6 (by decide)
  have h9 : p q 9 = p q 5 := p_reflect q hq0 5 (by decide)
  have hA := P_add4 (q^14) (q^5) (q^3) (q^2) q h140 h14
    (pow_ne_zero 5 hq0) (pow_ne_zero 3 hq0) (pow_ne_zero 2 hq0) hq0
  rw [show q^5*q^2=q^7 by ring,
    show q^5/q^2=q^3 by field_simp [hq0] <;> ring,
    show q^3*q=q^4 by ring,
    show q^3/q=q^2 by field_simp [hq0] <;> ring,
    show q^5*q=q^6 by ring,
    show q^5/q=q^4 by field_simp [hq0] <;> ring,
    show q^3*q^2=q^5 by ring,
    show q^3/q^2=q by field_simp [hq0] <;> ring,
    show q^5*q^3=q^8 by ring,
    show q^5/q^3=q^2 by field_simp [hq0] <;> ring,
    show q^2*q=q^3 by ring,
    show q^2/q=q by field_simp [hq0] <;> ring] at hA
  have hA' : p q 7*p q 3*p q 4*p q 2 -
      p q 6*p q 4*p q 5*p q 1 =
      q*p q 8*p q 2*p q 3*p q 1 := by
    simpa only [p,pow_one] using hA
  rw [h8] at hA'
  have hB := P_add4 (q^14) (q^6) (q^3) q 1 h140 h14
    (pow_ne_zero 6 hq0) (pow_ne_zero 3 hq0) hq0 one_ne_zero
  simp only [mul_one,div_one] at hB
  rw [show q^6*q=q^7 by ring,
    show q^6/q=q^5 by field_simp [hq0] <;> ring,
    show q^3*q=q^4 by ring,
    show q^3/q=q^2 by field_simp [hq0] <;> ring,
    show q^6*q^3=q^9 by ring,
    show q^6/q^3=q^3 by field_simp [hq0] <;> ring] at hB
  have hB' : p q 7*p q 5*p q 3*p q 3 -
      p q 6*p q 6*p q 4*p q 2 =
      q^2*p q 9*p q 3*p q 1*p q 1 := by
    simpa only [p,pow_one] using hB
  rw [h9] at hB'
  linear_combination -(p q 3*p q 5)*hA' + (p q 2*p q 4)*hB'

private def modSeven : Fin 7 × ℕ ≃ ℕ where
  toFun x := 7*x.2+x.1.val
  invFun n := (⟨n%7,Nat.mod_lt _ (by decide)⟩,n/7)
  left_inv x := by
    rcases x with ⟨i,n⟩
    have hi := i.isLt
    apply Prod.ext
    · apply Fin.ext
      change (7*n+i.val)%7=i.val
      omega
    · change (7*n+i.val)/7=n
      omega
  right_inv n := by
    change 7*(n/7)+n%7=n
    omega

private theorem qp_split7 (a Q : ℂ) (hQ : ‖Q‖ < 1) :
    qp a Q = ∏ i : Fin 7, qp (a*Q^i.val) (Q^7) := by
  let f := qPochhammerFactor a Q
  have hm : Multipliable (fun x : Fin 7 × ℕ => f (modSeven x)) :=
    (modSeven.multipliable_iff (f := f)).mpr (qPochhammer_converges a Q hQ).multipliable
  have hrow (i : Fin 7) :
      (fun n : ℕ => f (modSeven (i,n))) =
        qPochhammerFactor (a*Q^i.val) (Q^7) := by
    funext n
    simp only [f,modSeven,Equiv.coe_fn_mk,qPochhammerFactor,pow_add,pow_mul]
    ring
  have hQ7 := powDisk Q hQ 7 (by decide)
  have hrows (i : Fin 7) : Multipliable (fun n : ℕ => f (modSeven (i,n))) := by
    rw [hrow]
    exact (qPochhammer_converges _ _ hQ7).multipliable
  calc
    qp a Q = ∏' x : Fin 7 × ℕ, f (modSeven x) :=
      (modSeven.tprod_eq f).symm
    _ = ∏' i : Fin 7, ∏' n : ℕ, f (modSeven (i,n)) :=
      hm.tprod_prod' hrows
    _ = ∏' i : Fin 7, qp (a*Q^i.val) (Q^7) := by
      apply tprod_congr
      intro i
      rw [hrow]
      rfl
    _ = _ := by rw [tprod_fintype]

private theorem qp_split_pow (q : ℂ) (hq : ‖q‖ < 1) (r : ℕ) :
    qp (q^r) (q^2) = ∏ i : Fin 7, qp (q^(r+2*i.val)) (q^14) := by
  rw [qp_split7 _ _ (powDisk q hq 2 (by decide)),
    show (q^2)^7=q^14 by ring]
  apply Finset.prod_congr rfl
  intro i hi
  rw [pow_add,pow_mul]

private theorem E2_split (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    qp (q^2) (q^2) = qp (q^14) (q^14)*(p q 2*p q 4*p q 6) := by
  rw [p_eval q hq0 2 (by decide),p_eval q hq0 4 (by decide),
    p_eval q hq0 6 (by decide),qp_split_pow q hq 2]
  norm_num [Fin.prod_univ_succ] <;> ring

private theorem odd_split (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    qp q (q^2) = qp (q^7) (q^14)*(p q 1*p q 3*p q 5) := by
  have h := qp_split_pow q hq 1
  rw [pow_one] at h
  rw [p_eval q hq0 1 (by decide),p_eval q hq0 3 (by decide),
    p_eval q hq0 5 (by decide),h]
  norm_num [Fin.prod_univ_succ] <;> ring

private theorem gauss (q : ℂ) (hq : ‖q‖ < 1) :
    RNotes.PartI.Chapter18.psi q = (qp (q^2) (q^2))^2/qp q q := by
  change RNotes.PartII.Chapter01.Entry_1_6_6.psi q =
    (qp (q^2) (q^2))^2/qp q q
  rw [RNotes.PartII.Chapter01.Entry_1_6_6.psi_eq_gaussProduct q hq]
  have hE : qp q q ≠ 0 := qPochhammerInfinity_ne_zero_of_norm_lt_one q q hq hq
  apply (eq_div_iff hE).2
  calc
    _ = qp (q^2) (q^2)*(qp q q*qp (-q) q) := by ring
    _ = _ := by rw [qPochhammerInfinity_mul_neg q q hq]; ring

/-! ## Absolute summability and character reindexing -/

private noncomputable def L (q : ℂ) (n : ℕ) : ℂ := q^n/(1-q^n)
private noncomputable def H (q : ℂ) (n : ℕ) : ℂ := q^n/(1-q^(2*n))
private noncomputable def R (q : ℂ) (r : ℕ) : ℂ :=
  ∑' n : ℕ, H q (r+7*n)

private theorem L_summable (q : ℂ) (hq : ‖q‖ < 1) : Summable (L q) := by
  first | exact (summable_norm_pow_mul_geometric_div_one_sub (𝕜 := ℂ) 0 (r := q) hq)
        | (have hsimpa_aux := (summable_norm_pow_mul_geometric_div_one_sub (𝕜 := ℂ) 0 (r := q) hq); simp [L] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := (summable_norm_pow_mul_geometric_div_one_sub (𝕜 := ℂ) 0 (r := q) hq); simp [L] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta L; simpa [L] using (summable_norm_pow_mul_geometric_div_one_sub (𝕜 := ℂ) 0 (r := q) hq))
        | simpa [L] using (summable_norm_pow_mul_geometric_div_one_sub (𝕜 := ℂ) 0 (r := q) hq)

private theorem H_eq_sub (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    H q n = L q n-L (q^2) n := by
  by_cases hn : n = 0
  · subst n
    simp [H,L]
  · have h1 := one_sub_pow q hq n hn
    have h2 := one_sub_pow q hq (2*n) (by omega)
    have hp : (q^2)^n = q^(2*n) := (pow_mul q 2 n).symm
    have hp' : q^(2*n) = (q^n)^2 := by rw [Nat.mul_comm 2 n,pow_mul]
    simp only [H,L,hp,hp']
    rw [hp'] at h2
    field_simp [h1,h2] <;> ring

private theorem H_summable (q : ℂ) (hq : ‖q‖ < 1) : Summable (H q) :=
  ((L_summable q hq).sub (L_summable (q^2) (powDisk q hq 2 (by decide)))).congr
    (fun n => (H_eq_sub q hq n).symm)

private theorem chi_norm (n : ℕ) : ‖(chi7 n : ℂ)‖ ≤ 1 := by
  unfold chi7
  split_ifs <;> norm_num

private theorem chi_even (n : ℕ) : chi7 (2*n) = chi7 n := by
  unfold chi7
  split_ifs <;> omega

private theorem chi_period (r n : ℕ) : chi7 (r+7*n) = chi7 r := by
  unfold chi7
  rw [show (r+7*n)%7=r%7 by omega]

private theorem weighted_summable {f : ℕ → ℂ} (hf : Summable f) :
    Summable (fun n => (chi7 n : ℂ)*f n) := by
  apply hf.norm.of_norm_bounded
  intro n
  rw [norm_mul]
  calc
    _ ≤ 1*‖f n‖ := mul_le_mul_of_nonneg_right (chi_norm n) (norm_nonneg _)
    _ = _ := one_mul _

private theorem odd_to_half (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (chi7 (2*n+1) : ℂ)*q^(2*n+1)/(1-q^(2*n+1))) =
      ∑' n : ℕ, (chi7 n : ℂ)*H q n := by
  let f : ℕ → ℂ := fun n => (chi7 n : ℂ)*L q n
  let g : ℕ → ℂ := fun n => (chi7 n : ℂ)*L (q^2) n
  have hf : Summable f := weighted_summable (L_summable q hq)
  have hg : Summable g := weighted_summable (L_summable (q^2) (powDisk q hq 2 (by decide)))
  have he : Summable (fun n : ℕ => f (2*n)) := hf.comp_injective (by
    intro i j hij
    change 2*i=2*j at hij
    omega)
  have ho : Summable (fun n : ℕ => f (2*n+1)) := hf.comp_injective (by
    intro i j hij
    change 2*i+1=2*j+1 at hij
    omega)
  have hsplit := tsum_even_add_odd he ho
  have heq : (∑' n : ℕ, f (2*n)) = ∑' n : ℕ, g n := by
    apply tsum_congr
    intro n
    simp only [f,g,chi_even,L,pow_mul]
  rw [heq] at hsplit
  have hdiff : (∑' n : ℕ, (chi7 n : ℂ)*H q n) =
      (∑' n : ℕ, f n)-(∑' n : ℕ, g n) := by
    rw [← hf.tsum_sub hg]
    apply tsum_congr
    intro n
    dsimp only [f,g]
    rw [H_eq_sub q hq n]
    ring
  calc
    _ = ∑' n : ℕ, f (2*n+1) := by
      apply tsum_congr
      intro n
      simp only [f,L,mul_div_assoc]
    _ = _ := by rw [hdiff]; linear_combination hsplit

private theorem tsum_mod7 (f : ℕ → ℂ) (hf : Summable f) :
    (∑' n : ℕ, f n) = ∑ i : Fin 7, ∑' n : ℕ, f (7*n+i.val) := by
  have hs : Summable (fun x : Fin 7 × ℕ => f (7*x.2+x.1.val)) :=
    modSeven.summable_iff.mpr hf
  calc
    _ = ∑' x : Fin 7 × ℕ, f (7*x.2+x.1.val) :=
      (modSeven.tsum_eq f).symm
    _ = _ := by rw [hs.tsum_prod,tsum_fintype]

private theorem residue_split (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (chi7 n : ℂ)*H q n) =
      (R q 1-R q 6)+(R q 2-R q 5)-(R q 3-R q 4) := by
  have hrow (i : Fin 7) :
      (∑' n : ℕ, (chi7 (7*n+i.val) : ℂ)*H q (7*n+i.val)) =
        (chi7 i.val : ℂ)*R q i.val := by
    rw [R,← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [show 7*n+i.val=i.val+7*n by omega,chi_period]
  rw [tsum_mod7 _ (weighted_summable (H_summable q hq))]
  simp_rw [hrow]
  norm_num [Fin.sum_univ_succ,chi7] <;> ring

/-! ## The three Kronecker rows -/

private theorem kronecker_row (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (r : ℕ) (hr : 0 < r) (hr' : r ≤ 3) :
    R q r-R q (7-r) =
      q^r*(qp (q^14) (q^14))^2*p q (7-2*r)/(p q (2*r)*p q 7) := by
  let Q : ℂ := q^14
  let a : ℂ := q^(2*r)
  let z : ℂ := q^7
  have hQ : ‖Q‖ < 1 := powDisk q hq 14 (by decide)
  have hQ0 : Q ≠ 0 := pow_ne_zero 14 hq0
  have ha : a ≠ 0 := pow_ne_zero (2*r) hq0
  have hz0 : z ≠ 0 := pow_ne_zero 7 hq0
  have hz : ‖z‖ < 1 := powDisk q hq 7 (by decide)
  have haq : ‖a*Q‖ < 1 := by
    change ‖q^(2*r)*q^14‖ < 1
    rw [← pow_add]
    exact powDisk q hq (2*r+14) (by omega)
  have hqr : Q/a = q^(14-2*r) := pow_div q hq0 14 (2*r) (by omega)
  have hqz' : Q/z = q^7 := pow_div q hq0 14 7 (by decide)
  have hqa : ‖Q/a‖ < 1 := by
    rw [hqr]
    exact powDisk q hq (14-2*r) (by omega)
  have hqz : ‖Q/z‖ < 1 := by rw [hqz']; exact hz
  have h1 : 1-a ≠ 0 := one_sub_pow q hq (2*r) (by omega)
  have ha1 : a ≠ 1 := by
    intro h
    apply h1
    rw [h,sub_self]
  have hk := RNotes.PartIII.Chapter04.Entry_4_2_2.kronecker_hasSum
    a Q z ha hQ0 hQ haq hqa hz0 hz hqz ha1
  let g : ℤ → ℂ := fun n => q^r*z^n/(1-a*Q^n)
  have hfun : (fun n : ℤ => (q^r/(1-a))*((1-a)/(1-a*Q^n)*z^n)) = g := by
    funext n
    change (q^r/(1-a))*((1-a)/(1-a*Q^n)*z^n) = q^r*z^n/(1-a*Q^n)
    by_cases hd : 1-a*Q^n=0
    · simp [hd]
    · field_simp [h1,hd] <;> ring
  have hg : HasSum g ((q^r/(1-a))*
      RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue a (a*Q) Q z) := by
    rw [← hfun]
    exact hk.mul_left _
  have hpos (n : ℕ) : g (n : ℤ) = H q (r+7*n) := by
    change q^r*(q^7)^(n:ℤ)/(1-q^(2*r)*(q^14)^(n:ℤ)) =
      q^(r+7*n)/(1-q^(2*(r+7*n)))
    simp only [zpow_natCast]
    have hnum : q^r*(q^7)^n=q^(r+7*n) := by rw [pow_add,pow_mul]
    have hden : q^(2*r)*(q^14)^n=q^(2*(r+7*n)) := by
      rw [← pow_mul,← pow_add]
      congr 1 <;> omega
    rw [hnum,hden]
  have hneg (n : ℕ) : g (-((n : ℤ)+1)) = -H q (7-r+7*n) := by
    let d := 7-r+7*n
    change q^r*(q^7)^(-((n:ℤ)+1))/(1-q^(2*r)*(q^14)^(-((n:ℤ)+1))) =
      -(q^d/(1-q^(2*d)))
    rw [show (n:ℤ)+1=((n+1:ℕ):ℤ) by push_cast; ring]
    simp only [zpow_neg,zpow_natCast]
    have h7 : (q^7)^(n+1)=q^r*q^d := by
      rw [← pow_mul,← pow_add]
      congr 1 <;> dsimp [d] <;> omega
    have h14 : (q^14)^(n+1)=q^(2*r)*q^(2*d) := by
      rw [← pow_mul,← pow_add]
      congr 1 <;> dsimp [d] <;> omega
    rw [h7,h14]
    rw [show q^r*(q^r*q^d)⁻¹=(q^d)⁻¹ by
          field_simp [pow_ne_zero r hq0,pow_ne_zero d hq0] <;> ring,
        show q^(2*r)*(q^(2*r)*q^(2*d))⁻¹=(q^(2*d))⁻¹ by
          field_simp [pow_ne_zero (2*r) hq0,pow_ne_zero (2*d) hq0] <;> ring]
    rw [show 1-(q^(2*d))⁻¹=(q^(2*d)-1)/q^(2*d) by
          field_simp [pow_ne_zero (2*d) hq0] <;> ring,
      div_div_eq_mul_div,
      show q^(2*d)=(q^d)^2 by rw [Nat.mul_comm 2 d,pow_mul],
      show (q^d)⁻¹*(q^d)^2=q^d by field_simp [pow_ne_zero d hq0] <;> ring,
      show (q^d)^2-1=-(1-(q^d)^2) by ring,div_neg]
  have hposSum : Summable (fun n : ℕ => g (n : ℤ)) := by
    refine hg.summable.comp_injective ?_
    intro i j hij
    change (i : ℤ) = (j : ℤ) at hij
    omega
  have hnegSum : Summable (fun n : ℕ => g (-((n : ℤ)+1))) := by
    refine hg.summable.comp_injective ?_
    intro i j hij
    change -((i : ℤ)+1) = -((j : ℤ)+1) at hij
    omega
  have hrow : R q r-R q (7-r) =
      (q^r/(1-a))*
        RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue a (a*Q) Q z := by
    calc
      _ = (∑' n : ℕ, g (n:ℤ)) + (∑' n : ℕ, g (-((n:ℤ)+1))) := by
        simp only [hpos,hneg,tsum_neg,R,sub_eq_add_neg]
      _ = ∑' n : ℤ, g n :=
        (tsum_of_nat_of_neg_add_one hposSum hnegSum).symm
      _ = _ := hg.tsum_eq
  have hAZ : a*z = q^(2*r+7) := by
    change q^(2*r)*q^7=q^(2*r+7)
    rw [pow_add]
  have hquot : Q/(a*z)=q^(7-2*r) := by
    rw [hAZ]
    change q^14/q^(2*r+7)=q^(7-2*r)
    rw [pow_div q hq0 14 (2*r+7) (by omega),show 14-(2*r+7)=7-2*r by omega]
  have hpReflect : p q (7-2*r) = P Q (a*z) := by
    change P Q (q^(7-2*r))=P Q (a*z)
    rw [← hquot]
    exact P_reflect Q (a*z) hQ0 (mul_ne_zero ha hz0)
  have hBA : (a*Q)/a=Q := by field_simp [ha]
  have hBz : (a*Q)/(a*z)=Q/z := by field_simp [ha,hz0] <;> ring
  have hP : P Q a=(1-a)*qp (a*Q) Q*qp (Q/a) Q := by
    unfold P
    rw [qp_head a Q hQ]
  have hpa : qp (a*Q) Q ≠ 0 := qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ haq hQ
  have hpqa : qp (Q/a) Q ≠ 0 := qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hqa hQ
  have hpz : qp z Q ≠ 0 := qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hz hQ
  have hpqz : qp (Q/z) Q ≠ 0 := qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hqz hQ
  rw [hrow,hpReflect]
  change (q^r/(1-a))*RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue a (a*Q) Q z =
    q^r*(qp Q Q)^2*P Q (a*z)/(P Q a*P Q z)
  rw [RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue,hBA,hBz,hP]
  unfold P
  field_simp [h1,hpa,hpqa,hpz,hpqz] <;> ring


/-- Entry 18.2.13: `entry13` holds for all parameters. -/
theorem entry_18_2_13 (q : ℂ) : RNotes.PartI.Chapter18.entry13 q := by
  intro hq
  change q * RNotes.PartI.Chapter18.psi q * RNotes.PartI.Chapter18.psi (q^7) =
    ∑' n : ℕ, (chi7 (2*n+1) : ℂ)*q^(2*n+1)/(1-q^(2*n+1))
  change ‖q‖ < 1 at hq
  by_cases hq0 : q=0
  · subst q
    simp only [zero_mul]
    symm
    calc
      _ = ∑' _ : ℕ, (0 : ℂ) := by
        apply tsum_congr
        intro n
        simp [zero_pow (show 2*n+1 ≠ 0 by omega)]
      _ = _ := tsum_zero
  · let E := qp (q^14) (q^14)
    let o := qp (q^7) (q^14)
    have h14 := powDisk q hq 14 (by decide)
    have h7 := powDisk q hq 7 (by decide)
    have hE0 : E ≠ 0 := qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ h14 h14
    have ho0 : o ≠ 0 := qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ h7 h14
    have hp1 := p_ne q hq hq0 1 (by decide) (by decide)
    have hp2 := p_ne q hq hq0 2 (by decide) (by decide)
    have hp3 := p_ne q hq hq0 3 (by decide) (by decide)
    have hp4 := p_ne q hq hq0 4 (by decide) (by decide)
    have hp5 := p_ne q hq hq0 5 (by decide) (by decide)
    have hp6 := p_ne q hq hq0 6 (by decide) (by decide)
    have hp7 := p_ne q hq hq0 7 (by decide) (by decide)
    have hU := mul_ne_zero (mul_ne_zero hp2 hp4) hp6
    have hV := mul_ne_zero (mul_ne_zero hp1 hp3) hp5
    have htheta := theta_relation q hq hq0
    have hratio : p q 5/p q 2+q*p q 3/p q 4-q^2*p q 1/p q 6 =
        (p q 2*p q 4*p q 6)/(p q 1*p q 3*p q 5) := by
      calc
        _ = (p q 5*p q 4*p q 6+q*p q 3*p q 2*p q 6-
            q^2*p q 1*p q 2*p q 4)/(p q 2*p q 4*p q 6) := by
          field_simp [hp2,hp4,hp6] <;> ring
        _ = _ := by
          apply (div_eq_div_iff hU hV).2
          simpa only [pow_two] using htheta
    have hR1 : R q 1-R q 6=q*E^2*p q 5/(p q 2*p q 7) := by
      simpa only [E,pow_one] using kronecker_row q hq hq0 1 (by decide) (by decide)
    have hR2 : R q 2-R q 5=q^2*E^2*p q 3/(p q 4*p q 7) := by
      exact kronecker_row q hq hq0 2 (by decide) (by decide)
    have hR3 : R q 3-R q 4=q^3*E^2*p q 1/(p q 6*p q 7) := by
      exact kronecker_row q hq hq0 3 (by decide) (by decide)
    have hLam :
        (∑' n : ℕ, (chi7 (2*n+1) : ℂ)*q^(2*n+1)/(1-q^(2*n+1))) =
          q*E^2/p q 7*(p q 5/p q 2+q*p q 3/p q 4-q^2*p q 1/p q 6) := by
      rw [odd_to_half q hq,residue_split q hq,hR1,hR2,hR3]
      field_simp [hp2,hp4,hp6,hp7] <;> ring
    have hE2 : qp (q^2) (q^2) = E*(p q 2*p q 4*p q 6) :=
      E2_split q hq hq0
    have hO : qp q (q^2) = o*(p q 1*p q 3*p q 5) :=
      odd_split q hq hq0
    have hE1 : qp q q = qp q (q^2)*qp (q^2) (q^2) := by
      simpa only [pow_two] using qPochhammerInfinity_even_odd q q hq
    have hE7 : qp (q^7) (q^7)=o*E := by
      have h := qPochhammerInfinity_even_odd (q^7) (q^7) h7
      rw [show (q^7)^2=q^14 by ring,show q^7*q^7=q^14 by ring] at h
      exact h
    have hP7 : p q 7=o^2 := by
      rw [p_eval q hq0 7 (by decide)]
      change o*o=o^2
      ring
    have hg7 := gauss (q^7) h7
    simp only [show (q^7)^2=q^14 by ring] at hg7
    rw [hLam,hratio,hP7,gauss q hq,hg7,hE1,hE2,hE7,hO]
    change q*((E*(p q 2*p q 4*p q 6))^2/
        ((o*(p q 1*p q 3*p q 5))*(E*(p q 2*p q 4*p q 6))))*
        (E^2/(o*E)) =
      q*E^2/o^2*((p q 2*p q 4*p q 6)/(p q 1*p q 3*p q 5))
    field_simp [hE0,ho0,hp1,hp2,hp3,hp4,hp5,hp6] <;> ring

end RNotes.PartI.Chapter18.Entry_18_2_13


