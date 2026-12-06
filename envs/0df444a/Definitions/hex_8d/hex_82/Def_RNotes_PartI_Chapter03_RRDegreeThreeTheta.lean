-- Prove2me | Definitions.hex_8d.hex_82.Def_RNotes_PartI_Chapter03_RRDegreeThreeTheta
-- name    : RNotes_PartI_Chapter03_RRDegreeThreeTheta
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:19:02.438676+00:00
-- url     : https://prove2.me/theorems/8d8279d7-d720-5f91-9f6c-e6caa0fabf3d
-- title:
--   Lost Notebook formalization support module PartI.Chapter03.RRDegreeThreeTheta
-- statement:
--   Support module `RNotes.PartI.Chapter03.RRDegreeThreeTheta` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 42 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter03.RRDegreeThreeTheta of the rnote repository at 70aab5fc.

import Definitions.hex_d3.hex_df.Def_RNotes_PartI_Chapter03_RRUnitBridgeProof
import Definitions.hex_ee.hex_08.Def_RNotes_PartI_Chapter03_RRDegreeTwoLattice
import Definitions.hex_20.hex_96.Def_RNotes_PartI_Chapter01_ThetaGaloisShift
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Degree-three theta-product identity for Entry 3.2.11

This file provides the all-orders cubic theta-product proof for Entry 3.2.11,
which relates R(q) and R(q³). The proof uses multiplicative theta pairs and
their addition law, avoiding modular curve arguments.

Key results:
1. J_pair_parity: The parity decomposition for J(Q,ac)*J(Q,a/c)
2. J_add: the three-term addition law for J (proof open; the former detT lemmas were false)
3. P_add: The addition law for P products
4. P_split3: The index-3 splitting for P products
5. P_cube: The cube identity for P products
6. P_constant: The constant term identity
7. cleared_cubic: The cleared cubic theta identity
8. degreeThree_unitC: The degree-three identity for rrUnitC
10. degreeThree_rrUnit: The degree-three identity for rrUnit (real version)
-/

namespace RNotes.PartI.Chapter03.RRDegreeThreeTheta

open RNotes Filter
open scoped Topology BigOperators
open RNotes.PartI.Chapter03.RRDegreeTwoLattice (parityEquiv)

noncomputable abbrev qp (z Q : ℂ) : ℂ := qPochhammerInfinity z Q

noncomputable def P (Q z : ℂ) : ℂ := qp z Q * qp (Q/z) Q

noncomputable def jt (Q z : ℂ) (n : ℤ) : ℂ :=
  (-z)^n * Q^(thetaBackwardInteger n)

noncomputable def J (Q z : ℂ) : ℂ := ∑' n : ℤ, jt Q z n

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

theorem jt_summable (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : z ≠ 0) :
    Summable (jt Q z) := by
  have hd : ‖(-z)*(-(Q/z))‖ < 1 := by rwa [thetaArgs Q z hz]
  have hs := thetaSummable_of_norm_mul_lt_one (-z) (-(Q/z)) hd
  change Summable (ramanujanThetaTerm (-z) (-(Q/z))) at hs
  exact hs.congr (fun n => jt_eq Q z hz n)

theorem J_eq_P (Q z : ℂ) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1)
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

-- First-factor removal. Works at z=1 too; never divide by 1-z.
theorem qp_head (z Q : ℂ) (hQ : ‖Q‖ < 1) :
    qp z Q = (1-z)*qp (z*Q) Q := by
  exact RNotes.qPochhammerInfinity_one_step z Q hQ

theorem P_shift (Q z : ℂ) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hz : z ≠ 0) :
    P Q (Q*z) = -(P Q z)/z := by
  unfold P
  rw [show Q/(Q*z)=1/z by field_simp [hQ0,hz],
    qp_head (1/z) Q hQ, qp_head z Q hQ,
    show (1/z)*Q=Q/z by ring, show Q*z=z*Q by ring]
  field_simp [hz] <;> ring

theorem P_inv (Q z : ℂ) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hz : z ≠ 0) :
    P Q (1/z) = -(P Q z)/z := by
  unfold P
  rw [show Q/(1/z)=Q*z by field_simp [hz],
    qp_head (1/z) Q hQ, qp_head z Q hQ,
    show (1/z)*Q=Q/z by ring, show Q*z=z*Q by ring]
  field_simp [hz] <;> ring

theorem J_add (Q a b c : ℂ) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    J Q (a*c)*J Q (a/c)*J Q b^2 -
      J Q a^2*J Q (b*c)*J Q (b/c) =
      (b/c)*J Q (a*b)*J Q (a/b)*J Q c^2 := by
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
    dsimp [U,V]
    field_simp [hy] <;> ring
  have hsq (x : ℂ) (hx : x ≠ 0) :
      J Q x^2 = U x*V 1-V x*U 1 := by
    simpa only [mul_one,div_one,pow_two] using hdet x 1 hx one_ne_zero
  calc
    _ = (J Q (a*c)*J Q (a/c))*J Q b^2 -
          J Q a^2*(J Q (b*c)*J Q (b/c)) := by ring
    _ = (b/c)*(J Q (a*b)*J Q (a/b))*J Q c^2 := by
      rw [hdet a c ha hc, hsq b hb, hsq a ha,
        hdet b c hb hc, hdet a b ha hb, hsq c hc]
      field_simp [hb,hc] <;> ring
    _ = _ := by ring

theorem P_add (Q a b c : ℂ) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    P Q (a*c)*P Q (a/c)*P Q b^2 -
      P Q a^2*P Q (b*c)*P Q (b/c) =
      (b/c)*P Q (a*b)*P Q (a/b)*P Q c^2 := by
  have h := J_add Q a b c hQ0 hQ ha hb hc
  rw [J_eq_P Q (a*c) hQ0 hQ (mul_ne_zero ha hc),
    J_eq_P Q (a/c) hQ0 hQ (div_ne_zero ha hc),
    J_eq_P Q b hQ0 hQ hb,J_eq_P Q a hQ0 hQ ha,
    J_eq_P Q (b*c) hQ0 hQ (mul_ne_zero hb hc),
    J_eq_P Q (b/c) hQ0 hQ (div_ne_zero hb hc),
    J_eq_P Q (a*b) hQ0 hQ (mul_ne_zero ha hb),
    J_eq_P Q (a/b) hQ0 hQ (div_ne_zero ha hb),
    J_eq_P Q c hQ0 hQ hc] at h
  have hE := RNotes.Upstream.eulerFunction_ne_zero Q hQ
  apply mul_left_cancel₀ (pow_ne_zero 4 hE)
  linear_combination h

private theorem qpMult (z Q : ℂ) (hQ : ‖Q‖ < 1) :
    Multipliable (qPochhammerFactor z Q) :=
  (qPochhammer_converges z Q hQ).multipliable

-- The actual index is 3*n+i, including index zero.
def split3Equiv : Fin 3 × ℕ ≃ ℕ where
  toFun p := 3*p.2+p.1.val
  invFun n := (⟨n%3,Nat.mod_lt _ (by decide)⟩,n/3)
  left_inv p := by
    rcases p with ⟨i,n⟩
    have hi := i.isLt
    apply Prod.ext
    · apply Fin.ext
      change (3*n+i.val)%3=i.val
      omega
    · change (3*n+i.val)/3=n
      omega
  right_inv n := by
    change 3*(n/3)+n%3=n
    omega

theorem qp_split3 (z Q : ℂ) (hQ : ‖Q‖ < 1) :
    qp z Q = qp z (Q^3)*qp (z*Q) (Q^3)*qp (z*Q^2) (Q^3) := by
  let f := qPochhammerFactor z Q
  have hm : Multipliable (fun p : Fin 3 × ℕ => f (split3Equiv p)) :=
    (split3Equiv.multipliable_iff (f := f)).mpr (qpMult z Q hQ)
  have hrow (i : Fin 3) :
      (fun n : ℕ => f (split3Equiv (i,n))) =
        qPochhammerFactor (z*Q^i.val) (Q^3) := by
    funext n
    simp only [f,split3Equiv,Equiv.coe_fn_mk,qPochhammerFactor,
      pow_add,pow_mul]
    ring
  have hQ3 := powDisk Q hQ 3 (by decide)
  have hrows (i : Fin 3) : Multipliable (fun n : ℕ => f (split3Equiv (i,n))) := by
    rw [hrow]
    exact qpMult _ _ hQ3
  calc
    qp z Q = ∏' p : Fin 3 × ℕ, f (split3Equiv p) :=
      (split3Equiv.tprod_eq f).symm
    _ = ∏' i : Fin 3, ∏' n : ℕ, f (split3Equiv (i,n)) :=
      hm.tprod_prod' hrows
    _ = ∏' i : Fin 3, qp (z*Q^i.val) (Q^3) := by
      apply tprod_congr
      intro i
      rw [hrow]
      rfl
    _ = _ := by rw [tprod_fintype,Fin.prod_univ_three]; simp

theorem P_split3 (Q z : ℂ) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hz : z ≠ 0) :
    P Q z = P (Q^3) z * P (Q^3) (Q*z) * P (Q^3) (Q^2*z) := by
  unfold P
  rw [qp_split3 z Q hQ,qp_split3 (Q/z) Q hQ,
    show Q^3/(Q*z)=Q^2/z by field_simp [hQ0,hz] <;> ring,
    show Q^3/(Q^2*z)=Q/z by field_simp [hQ0,hz] <;> ring,
    show Q/z*Q=Q^2/z by ring,show Q/z*Q^2=Q^3/z by ring,
    show Q*z=z*Q by ring,show Q^2*z=z*Q^2 by ring]
  ring

theorem P_splitShift (Q z : ℂ) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hz : z ≠ 0) :
    P (Q^3) z * P (Q^3) (Q*z) * P (Q^3) (z/Q) =
      -(z/Q)*P Q z := by
  have hs := P_shift (Q^3) (z/Q) (pow_ne_zero 3 hQ0)
    (powDisk Q hQ 3 (by decide)) (div_ne_zero hz hQ0)
  rw [show Q^3*(z/Q)=Q^2*z by field_simp [hQ0] <;> ring] at hs
  have hs' : P (Q^3) (z/Q)=-(z/Q)*P (Q^3) (Q^2*z) := by
    field_simp [hQ0,hz] at hs ⊢
    linear_combination hs
  rw [hs',P_split3 Q z hQ0 hQ hz]
  ring

private theorem omega_factor (w t : ℂ) (h3 : w^3=1)
    (hs : w^2+w+1=0) :
    (1-t)*(1-w*t)*(1-w^2*t)=1-t^3 := by
  have hh : (1-w*t)*(1-w^2*t)=1+t+t^2 := by
    linear_combination t^2*h3-t*hs
  rw [mul_assoc,hh]
  ring

theorem qp_cube (z Q w : ℂ) (hQ : ‖Q‖ < 1) (h3 : w^3=1)
    (hs : w^2+w+1=0) :
    qp z Q * qp (w*z) Q * qp (w^2*z) Q = qp (z^3) (Q^3) := by
  have h1 := qpMult z Q hQ
  have h2 := qpMult (w*z) Q hQ
  have h4 := qpMult (w^2*z) Q hQ
  unfold qp qPochhammerInfinity
  rw [← h1.tprod_mul h2, ← (h1.mul h2).tprod_mul h4]
  apply tprod_congr
  intro n
  simp only [qPochhammerFactor]
  rw [show w*z*Q^n=w*(z*Q^n) by ring,
    show w^2*z*Q^n=w^2*(z*Q^n) by ring,omega_factor w _ h3 hs]
  rw [mul_pow]
  have hp : (Q^n)^3=(Q^3)^n := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm n 3]
  rw [hp]

private theorem omega_inv (w : ℂ) (hw : w ≠ 0) (h3 : w^3=1) :
    1/w=w^2 := by field_simp [hw]; linear_combination -h3

theorem P_cube (Q z w : ℂ) (hQ : ‖Q‖ < 1) (hz : z ≠ 0)
    (hw : w ≠ 0) (h3 : w^3=1) (hs : w^2+w+1=0) :
    P Q z*P Q (w*z)*P Q (z/w)=P (Q^3) (z^3) := by
  have hzw : z/w=w^2*z := by
    calc z/w=z*(1/w) := by ring
      _ = _ := by rw [omega_inv w hw h3]; ring
  have h1 : Q/(w*z)=w^2*(Q/z) := by
    rw [← omega_inv w hw h3]; field_simp [hz,hw] <;> ring
  have h2 : Q/(z/w)=w*(Q/z) := by field_simp [hz,hw] <;> ring
  calc
    _ = (qp z Q*qp (w*z) Q*qp (w^2*z) Q) *
        (qp (Q/z) Q*qp (w*(Q/z)) Q*qp (w^2*(Q/z)) Q) := by
      unfold P
      rw [h1,h2,hzw]
      ring
    _ = _ := by rw [qp_cube z Q w hQ h3 hs,
        qp_cube (Q/z) Q w hQ h3 hs,P,div_pow]

theorem P_constant (Q w : ℂ) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1)
    (hw : w ≠ 0) (h3 : w^3=1) (hs : w^2+w+1=0) :
    P Q w * P (Q^3) Q = 1-w := by
  have hE3 := RNotes.Upstream.eulerFunction_ne_zero (Q^3)
    (powDisk Q hQ 3 (by decide))
  have hE3' : qp (Q^3) (Q^3) ≠ 0 := hE3
  have hsplit : qp Q Q = P (Q^3) Q * qp (Q^3) (Q^3) := by
    rw [qp_split3 Q Q hQ]
    unfold P
    rw [show Q^3/Q=Q^2 by field_simp [hQ0] <;> ring,
      show Q*Q=Q^2 by ring,show Q*Q^2=Q^3 by ring]
  have hc := qp_cube Q Q w hQ h3 hs
  have hW : P Q w=(1-w)*(qp (w*Q) Q*qp (w^2*Q) Q) := by
    unfold P
    rw [qp_head w Q hQ,
      show Q/w=w^2*Q by
        rw [← omega_inv w hw h3]; ring]
    ring
  apply mul_left_cancel₀ hE3'
  rw [hW]
  calc
    _ = (1-w)*((P (Q^3) Q*qp (Q^3) (Q^3)) *
          qp (w*Q) Q*qp (w^2*Q) Q) := by ring
    _ = _ := by rw [← hsplit,hc]; ring

private theorem cubic_core_algebra
    (q A B C D W V w X Y Z L X' Y' Z' L' : ℂ)
    (hq : q ≠ 0) (hw : w ≠ 0) (hs : w^2+w+1=0)
    (hA : A*X*Y=C) (hB : B*Z*L=D)
    (hC : C*X'*Y'=-(1/q^2)*B) (hD : D*Z'*L'=A)
    (hW : W*V=1-w)
    (hF : X*Y*B^2-A^2*Z*L =
      (q^2/w)*B*(-A/q)*W^2)
    (hG : X'*Y'*D^2-C^2*Z'*L' =
      q*D*(-C/q^3)*V^2) :
    (C*B^3-A^3*D)*(B*D^3+q^2*A*C^3) =
      3*q*A^2*B^2*C^2*D^2 := by
  have h1 : C*B^3-A^3*D=-(q/w)*W^2*A^2*B^2 := by
    calc
      _ = A*B*(X*Y*B^2-A^2*Z*L) := by rw [← hA,← hB]; ring
      _ = _ := by rw [hF]; field_simp [hq,hw] <;> ring
  have h2 : B*D^3+q^2*A*C^3=V^2*C^2*D^2 := by
    calc
      _ = -q^2*((-(1/q^2)*B)*D^3-A*C^3) := by
        field_simp [hq] <;> ring
      _ = -q^2*C*D*(X'*Y'*D^2-C^2*Z'*L') := by
        rw [← hC,← hD]
        ring
      _ = _ := by rw [hG]; field_simp [hq] <;> ring
  calc
    _ = (-(q/w)*W^2*A^2*B^2)*(V^2*C^2*D^2) := by rw [h1,h2]
    _ = -(q/w)*W^2*V^2*A^2*B^2*C^2*D^2 := by ring
    _ = -(q/w)*(W*V)^2*A^2*B^2*C^2*D^2 := by ring
    _ = -(q/w)*(1-w)^2*A^2*B^2*C^2*D^2 := by rw [hW]
    _ = -(q/w)*(-3*w)*A^2*B^2*C^2*D^2 := by
      have hw2 : (1-w)^2 = -3*w := by
        linear_combination hs
      rw [hw2]
    _ = 3*q*A^2*B^2*C^2*D^2 := by
      field_simp [hw] <;> ring

private theorem ratio_cubic_algebra (q A B C D : ℂ)
    (hB : B ≠ 0) (hD : D ≠ 0)
    (h : (C*B^3-A^3*D)*(B*D^3+q^2*A*C^3)=
      3*q*A^2*B^2*C^2*D^2) :
    (C/D-(A/B)^3)*(1+q^2*(A/B)*(C/D)^3)=
      3*q*(A/B)^2*(C/D)^2 := by
  calc
    _ = ((C*B^3-A^3*D)*(B*D^3+q^2*A*C^3))/(B^4*D^4) := by
      field_simp [hB,hD] <;> ring
    _ = _ := by rw [h]; field_simp [hB,hD] <;> ring

-- The main cubic theta identity
private noncomputable def Q (q : ℂ) : ℂ := q^5
private noncomputable def M (q : ℂ) : ℂ := (q^5)^3

private theorem P_rr_first (q : ℂ) (hq0 : q ≠ 0) :
    P (q^5) q = qp q (q^5)*qp (q^4) (q^5) := by
  unfold P
  rw [show q^5/q=q^4 by field_simp [hq0] <;> ring]

private theorem P_rr_second (q : ℂ) (hq0 : q ≠ 0) :
    P (q^5) (q^2) = qp (q^2) (q^5)*qp (q^3) (q^5) := by
  unfold P
  rw [show q^5/q^2=q^3 by field_simp [hq0] <;> ring]

private theorem P_rr_second_ne (q : ℂ) (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) : P (q^5) (q^2) ≠ 0 := by
  rw [P_rr_second q hq0]
  exact mul_ne_zero
    (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (powDisk q hq 2 (by decide)) (powDisk q hq 5 (by decide)))
    (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (powDisk q hq 3 (by decide)) (powDisk q hq 5 (by decide)))

-- The cleared cubic identity
theorem cleared_cubic (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    let A := P (q^5) q
    let B := P (q^5) (q^2)
    let C := P ((q^5)^3) (q^3)
    let D := P ((q^5)^3) (q^6)
    (C*B^3-A^3*D)*(B*D^3+q^2*A*C^3) =
      3*q*A^2*B^2*C^2*D^2 := by
  dsimp only
  let A := P (q^5) q
  let B := P (q^5) (q^2)
  let C := P ((q^5)^3) (q^3)
  let D := P ((q^5)^3) (q^6)
  have hQ0 : q^5 ≠ 0 := pow_ne_zero 5 hq0
  have hQ : ‖q^5‖ < 1 := powDisk q hq 5 (by decide)
  have hM0 : (q^5)^3 ≠ 0 := pow_ne_zero 3 hQ0
  have hM : ‖(q^5)^3‖ < 1 := powDisk (q^5) hQ 3 (by decide)
  let w : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2
  have hsqrt : ((Real.sqrt 3 : ℝ) : ℂ)^2 = 3 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))
  have hs : w^2 + w + 1 = 0 := by
    dsimp [w]
    calc
      _ = (Complex.I^2*((Real.sqrt 3 : ℝ) : ℂ)^2+3)/4 := by ring
      _ = 0 := by rw [Complex.I_sq,hsqrt]; norm_num
  have h3 : w^3 = 1 := by
    linear_combination (w-1)*hs
  have hw : w ≠ 0 := by
    intro h
    rw [h] at h3
    norm_num at h3
  have hP3 : P ((q^5)^3) (q^3) = C := rfl
  have hP6 : P ((q^5)^3) (q^6) = D := rfl
  have hP9 : P ((q^5)^3) (q^9) = D := by
    change P ((q^5)^3) (q^9) = P ((q^5)^3) (q^6)
    unfold P
    rw [show (q^5)^3/q^9=q^6 by field_simp [hq0] <;> ring,
      show (q^5)^3/q^6=q^9 by field_simp [hq0] <;> ring]
    ring
  have hBreflect : P (q^5) (q^3) = B := by
    change P (q^5) (q^3) = P (q^5) (q^2)
    unfold P
    rw [show q^5/q^3=q^2 by field_simp [hq0] <;> ring,
      show q^5/q^2=q^3 by field_simp [hq0] <;> ring]
    ring
  have hShift6 : P (q^5) (q^6) = -A/q := by
    simpa only [A, show q^5*q=q^6 by ring] using
      P_shift (q^5) q hQ0 hQ hq0
  have hc1 := P_cube (q^5) q w hQ hq0 hw h3 hs
  have hc2 := P_cube (q^5) (q^2) w hQ (pow_ne_zero 2 hq0) hw h3 hs
  have hA : A*P (q^5) (q*w)*P (q^5) (q/w)=C := by
    simpa only [A,C,mul_comm q w] using hc1
  have hB : B*P (q^5) (q^2*w)*P (q^5) (q^2/w)=D := by
    simpa only [B,D,mul_comm (q^2) w,show (q^2)^3=q^6 by ring] using hc2
  have hC : C*P ((q^5)^3) (q^3*(q^5))*P ((q^5)^3) (q^3/(q^5))=-(1/q^2)*B := by
    have h := P_splitShift (q^5) (q^3) hQ0 hQ (pow_ne_zero 3 hq0)
    have hr : q^3/q^5=1/q^2 := by field_simp [hq0] <;> ring
    rw [hBreflect,hr,mul_comm (q^5) (q^3)] at h
    simpa only [C,hr] using h
  have hD : D*P ((q^5)^3) (q^6*(q^5))*P ((q^5)^3) (q^6/(q^5))=A := by
    have h := P_splitShift (q^5) (q^6) hQ0 hQ (pow_ne_zero 6 hq0)
    have hr : q^6/q^5=q := by field_simp [hq0] <;> ring
    rw [hShift6,hr,mul_comm (q^5) (q^6)] at h
    calc
      _ = -q*(-A/q) := by simpa only [D,hr] using h
      _ = A := by field_simp [hq0] <;> ring
  have hF :
      P (q^5) (q*w)*P (q^5) (q/w)*B^2 -
        A^2*P (q^5) (q^2*w)*P (q^5) (q^2/w) =
      (q^2/w)*B*(-A/q)*(P (q^5) w)^2 := by
    have h := P_add (q^5) q (q^2) w hQ0 hQ hq0 (pow_ne_zero 2 hq0) hw
    rw [show q*q^2=q^3 by ring,hBreflect,
      show q/q^2=1/q by field_simp [hq0] <;> ring,
      P_inv (q^5) q hQ0 hQ hq0] at h
    exact h
  have hG :
      P ((q^5)^3) (q^3*(q^5))*P ((q^5)^3) (q^3/(q^5))*D^2 -
        C^2*P ((q^5)^3) (q^6*(q^5))*P ((q^5)^3) (q^6/(q^5)) =
      q*D*(-C/q^3)*(P ((q^5)^3) (q^5))^2 := by
    have h := P_add ((q^5)^3) (q^3) (q^6) (q^5) hM0 hM
      (pow_ne_zero 3 hq0) (pow_ne_zero 6 hq0) hQ0
    rw [show q^3*q^6=q^9 by ring,hP9,
      show q^3/q^6=1/q^3 by field_simp [hq0] <;> ring,
      P_inv ((q^5)^3) (q^3) hM0 hM (pow_ne_zero 3 hq0)] at h
    have hr : q^6/(q^5)=q := by (try dsimp [Q]); field_simp [hq0] <;> ring
    simpa only [hr] using h
  exact cubic_core_algebra q A B C D (P (q^5) w) (P ((q^5)^3) (q^5)) w
    (P (q^5) (q*w)) (P (q^5) (q/w)) (P (q^5) (q^2*w)) (P (q^5) (q^2/w))
    (P ((q^5)^3) (q^3*(q^5))) (P ((q^5)^3) (q^3/(q^5)))
    (P ((q^5)^3) (q^6*(q^5))) (P ((q^5)^3) (q^6/(q^5)))
    hq0 hw hs hA hB hC hD (P_constant (q^5) w hQ0 hQ hw h3 hs) hF hG

theorem degreeThree_unitC (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    let a := RRThetaBridge.rrUnitC q
    let b := RRThetaBridge.rrUnitC (q^3)
    (b-a^3)*(1+q^2*a*b^3)=3*q*a^2*b^2 := by
  have h3 := powDisk q hq 3 (by decide)
  have h30 := pow_ne_zero 3 hq0
  let A := P (q^5) q
  let B := P (q^5) (q^2)
  let C := P ((q^5)^3) (q^3)
  let D := P ((q^5)^3) (q^6)
  have hB : B ≠ 0 := P_rr_second_ne q hq0 hq
  have hD : D ≠ 0 := by
    dsimp [D]
    rw [show (q^5)^3=(q^3)^5 by ring,
      show q^6=(q^3)^2 by ring]
    exact P_rr_second_ne (q^3) h30 h3
  have ha : RRThetaBridge.rrUnitC q=A/B := by
    dsimp [A,B,RRThetaBridge.rrUnitC]
    rw [P_rr_first q hq0,P_rr_second q hq0]
  have hb : RRThetaBridge.rrUnitC (q^3)=C/D := by
    dsimp [C,D,RRThetaBridge.rrUnitC]
    rw [show (q^5)^3=(q^3)^5 by ring,
      show q^6=(q^3)^2 by ring,
      P_rr_first (q^3) h30,P_rr_second (q^3) h30]
  dsimp only
  rw [ha,hb]
  exact ratio_cubic_algebra q A B C D hB hD (cleared_cubic q hq0 hq)

/-- The degree-three identity for rrUnit (real version). -/
theorem degreeThree_rrUnit (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (RRUnitBridge.rrUnit (q^3)-RRUnitBridge.rrUnit q^3)*
      (1+q^2*RRUnitBridge.rrUnit q*RRUnitBridge.rrUnit (q^3)^3)=
      3*q*RRUnitBridge.rrUnit q^2*RRUnitBridge.rrUnit (q^3)^2 := by
  have hq : |q| < 1 := by simpa [abs_of_pos hq0] using hq1
  have hq3 : |q^3| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg q) hq (by decide)
  have hc : ‖(q:ℂ)‖ < 1 := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hq
  have hc0 : (q:ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have h := degreeThree_unitC (q:ℂ) hc0 hc
  dsimp only at h
  have h1 : (RRUnitBridge.rrUnit q : ℂ)=RRThetaBridge.rrUnitC (q:ℂ) :=
    RRThetaBridge.rrUnitR_cast q hq
  have h3 : (RRUnitBridge.rrUnit (q^3) : ℂ)=RRThetaBridge.rrUnitC ((q:ℂ)^3) := by
    first | exact RRThetaBridge.rrUnitR_cast (q^3) hq3 | (have hsimpa_aux := RRThetaBridge.rrUnitR_cast (q^3) hq3; simp only [Complex.ofReal_pow] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := RRThetaBridge.rrUnitR_cast (q^3) hq3; simp only [Complex.ofReal_pow] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa only [Complex.ofReal_pow] using RRThetaBridge.rrUnitR_cast (q^3) hq3
  rw [← h1,← h3] at h
  exact_mod_cast h

end RNotes.PartI.Chapter03.RRDegreeThreeTheta


