-- Prove2me | Definitions.hex_30.hex_2f.Def_RNotes_PartI_Chapter17_Entry_17_3_12
-- name    : RNotes_PartI_Chapter17_Entry_17_3_12
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T22:10:13.913003+00:00
-- url     : https://prove2.me/theorems/302f040b-008e-5584-897f-6ac9dfe87190
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_3_12
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_3_12` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 61 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_3_12 of the rnote repository at 163a232e.

import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge
import Definitions.hex_20.hex_96.Def_RNotes_PartI_Chapter01_ThetaGaloisShift

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 17.3.12

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 17.3.12.
The statement is the proposition `RNotes.PartI.Chapter17.e17312` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter17.Entry_17_3_12

open RNotes RNotes.PartI.Chapter17

open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter05.ClassInvariantBridge
open Filter Topology
open scoped BigOperators

/-! Local copies of the private series and product adapters from
Chapter05.ThetaConstants at the source pin. -/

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

private lemma pow_disk (z : ℝ) (h0 : 0 < z) (h1 : z < 1)
    (d : ℕ) (hd : d ≠ 0) : z^d < 1 :=
  pow_lt_one₀ h0.le h1 hd

private lemma pow_int (z : ℝ) (d : ℕ) (n : ℤ) :
    (z^d)^n = z^((d:ℤ)*n) := by
  rw [zpow_mul,zpow_natCast]

private lemma negOne_double (n : ℤ) : (-1:ℝ)^(2*n)=1 := by
  rw [zpow_mul]
  norm_num

private lemma negOne_square (n : ℤ) : (-1:ℝ)^(n^2)=(-1:ℝ)^n := by
  rw [show n^2=n+2*thetaBackwardInteger n by
    nlinarith only [two_mul_thetaBackwardInteger n],
    zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0),negOne_double,mul_one]

private lemma tri_reflect (n : ℤ) :
    thetaForwardInteger (-n-1)=thetaForwardInteger n := by
  nlinarith only [two_mul_thetaForwardInteger n,
    two_mul_thetaForwardInteger (-n-1)]

private lemma tri_even_lane (s t : ℤ) :
    (-1:ℝ)^(thetaForwardInteger (s+t)+thetaForwardInteger (s-t)) =
      (-1:ℝ)^t := by
  have h : thetaForwardInteger (s+t)+thetaForwardInteger (s-t) =
      s*(s+1)+t^2 := by
    nlinarith only [two_mul_thetaForwardInteger (s+t),
      two_mul_thetaForwardInteger (s-t)]
  rw [h, ← two_mul_thetaForwardInteger s,
    zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0),negOne_double,
    one_mul,negOne_square]

private lemma sum_split (e : (Fin 2 × ℤ × ℤ) ≃ (ℤ × ℤ))
    (w : ℤ × ℤ → ℝ) (hw : Summable w) :
    (∑' p : ℤ × ℤ, w p) =
      (∑' p : ℤ × ℤ, w (e (0,p))) +
      (∑' p : ℤ × ℤ, w (e (1,p))) := by
  let w' : Fin 2 × ℤ × ℤ → ℝ := fun p => w (e p)
  have hw' : Summable w' := (e.summable_iff (f := w)).mpr hw
  calc
    _ = ∑' p : Fin 2 × ℤ × ℤ, w' p := (e.tsum_eq w).symm
    _ = (∑' p : ℤ × ℤ, w' (0,p)) + (∑' p : ℤ × ℤ, w' (1,p)) := by
      rw [hw'.tsum_prod, tsum_fintype, Fin.sum_univ_two]
    _ = _ := rfl

private lemma lane_summable (e : (Fin 2 × ℤ × ℤ) ≃ (ℤ × ℤ))
    (w : ℤ × ℤ → ℝ) (hw : Summable w) (j : Fin 2) :
    Summable (fun p : ℤ × ℤ => w (e (j,p))) := by
  have hw' : Summable (fun p : Fin 2 × ℤ × ℤ => w (e p)) :=
    (e.summable_iff (f := w)).mpr hw
  exact hw'.prod_factor j

private def reflectPair : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.2,p.1+1)
  invFun p := (p.2-1,p.1)
  left_inv p := by rcases p with ⟨s,t⟩; simp
  right_inv p := by rcases p with ⟨s,t⟩; simp

private def parityY : (Fin 2 × ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.2.1,2*p.2.2+(p.1.val:ℤ))
  invFun p := (tcResidue p.2 0,p.1,p.2/2)
  left_inv p := by
    rcases p with ⟨r,s,t⟩
    have hr0 : 0 ≤ (r.val:ℤ) := by positivity
    have hr2 : (r.val:ℤ) < 2 := by exact_mod_cast r.isLt
    have hm : (2*t+(r.val:ℤ)+0)%2=(r.val:ℤ) := by omega
    have hd : (2*t+(r.val:ℤ))/2=t := by omega
    apply Prod.ext
    · apply Fin.ext
      change Int.toNat ((2*t+(r.val:ℤ)+0)%2)=r.val
      rw [hm]
      simp
    · change (s,(2*t+(r.val:ℤ))/2)=(s,t)
      rw [hd]
  right_inv p := by
    rcases p with ⟨s,t⟩
    have h0 : 0 ≤ (t+0)%2 := Int.emod_nonneg _ (by norm_num)
    have hc := Int.toNat_of_nonneg h0
    change (s,2*(t/2)+(Int.toNat ((t+0)%2):ℤ))=(s,t)
    rw [hc]
    apply Prod.ext <;> dsimp <;> omega

/-- The signed and unsigned odd-square series. The signs are triangular. -/
private noncomputable def OT (z e : ℝ) (n : ℤ) : ℝ :=
  e^thetaForwardInteger n * z^((2*n+1)^2)

private noncomputable def P (z e : ℝ) : ℝ :=
  z*(ramanujanTheta ((e:ℂ)*(z:ℂ)^8) 1).re

private lemma P_hasSum (z e : ℝ) (h0 : 0 < z) (h1 : z < 1)
    (he : e=1 ∨ e= -1) : HasSum (OT z e) (P z e) := by
  have hz8 := pow_disk z h0 h1 8 (by decide)
  have hd : ‖(e:ℂ)*(z:ℂ)^8*1‖ < 1 := by
    rcases he with rfl|rfl <;>
      simpa [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h0] using hz8
  let f : ℤ → ℝ := fun n => e^thetaForwardInteger n * z^(8*thetaForwardInteger n)
  have hf : HasSum f (ramanujanTheta ((e:ℂ)*(z:ℂ)^8) 1).re := by
    apply tc_real_hasSum _ _ _ hd
    intro n
    have h8 : (8:ℤ)*thetaForwardInteger n =
        ((8*thetaForwardExponent n:ℕ):ℤ) := by
      rw [Nat.cast_mul,thetaForwardExponent_cast]
      norm_num
    change ramanujanThetaTerm ((e:ℂ)*(z:ℂ)^8) 1 n =
      ((e^thetaForwardInteger n*z^(8*thetaForwardInteger n):ℝ):ℂ)
    rw [ramanujanThetaTerm,one_pow,mul_one,mul_pow,Complex.ofReal_mul,
      Complex.ofReal_zpow,Complex.ofReal_zpow,h8,zpow_natCast,
      ← thetaForwardExponent_cast n,zpow_natCast,pow_mul]
  have hscaled := hf.mul_left z
  have heq : (fun n => z*f n) = OT z e := by
    funext n
    unfold OT
    dsimp [f]
    have ht : (2*n+1)^2=1+8*thetaForwardInteger n := by
      nlinarith only [two_mul_thetaForwardInteger n]
    rw [ht,zpow_add₀ h0.ne',zpow_one]
    ring
  rw [heq] at hscaled
  exact hscaled

private lemma P_one (z : ℝ) (hz : 0 < z) :
    P z 1 = thetaTwo (z^4) := by
  have hr : (z^4)^((1:ℝ)/4)=z := by
    rw [← Real.rpow_natCast_mul hz.le 4 ((1:ℝ)/4),
      show ((4:ℕ):ℝ)*((1:ℝ)/4)=1 by norm_num,Real.rpow_one]
  unfold P thetaTwo
  rw [hr]
  simp only [Complex.ofReal_one,one_mul,Complex.ofReal_pow,← pow_mul] <;> norm_num

private lemma P_neg_pos (z : ℝ) (h0 : 0 < z) (h1 : z < 1) :
    0 < P z (-1) := by
  have h8 := pow_disk z h0 h1 8 (by decide)
  have hz8 : 0 < z^8 := pow_pos h0 _
  have ha : |z^8| < 1 := by simpa [abs_of_pos hz8] using h8
  have hb : |-(z^8)| < 1 := by simpa only [abs_neg] using ha
  have hp := theta_product_re (-(z^8)) 1 (neg_ne_zero.mpr hz8.ne')
    one_ne_zero (by simpa only [mul_one] using hb)
  simp only [neg_neg,mul_one,Complex.ofReal_neg,Complex.ofReal_pow,
    Complex.ofReal_one] at hp
  have hshift : realQPoch (-1) (-(z^8)) =
      2*realQPoch (z^8) (-(z^8)) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_mul,ofReal_realQPoch _ _ hb,
      Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_pow,Complex.ofReal_ofNat]
    simpa only [neg_neg] using
      (qPochhammerInfinity_neg_one_shift (-(z:ℂ)^8)
        (by simpa [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h0] using h8))
  have hA := realQPoch_pos (z^8) (-(z^8)) ha hb
  have hB := realQPoch_pos (-(z^8)) (-(z^8)) hb hb
  unfold P
  simp only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul]
  rw [hp,hshift]
  positivity

private noncomputable def OP (z : ℝ) (d : ℕ) (e : ℝ) (p : ℤ × ℤ) : ℝ :=
  OT z e p.1 * OT (z^d) e p.2

private lemma OP_hasSum (z : ℝ) (d : ℕ) (e : ℝ)
    (h0 : 0 < z) (h1 : z < 1) (hd : d ≠ 0) (he : e=1 ∨ e= -1) :
    HasSum (OP z d e) (P z e * P (z^d) e) :=
  tc_pair_hasSum (P_hasSum z e h0 h1 he)
    (P_hasSum (z^d) e (pow_pos h0 _) (pow_disk z h0 h1 d hd) he)

private lemma OP_eval (z : ℝ) (d : ℕ) (e : ℝ) (hz : z ≠ 0) (he : e ≠ 0)
    (m n : ℤ) :
    OP z d e (m,n) =
      e^(thetaForwardInteger m+thetaForwardInteger n) *
        z^((2*m+1)^2+(d:ℤ)*(2*n+1)^2) := by
  unfold OP OT
  calc
    _ = (e^thetaForwardInteger m*e^thetaForwardInteger n) *
        (z^((2*m+1)^2)*(z^d)^((2*n+1)^2)) := by ring
    _ = _ := by rw [pow_int,← zpow_add₀ he,← zpow_add₀ hz]

private lemma OT_reflect (z e : ℝ) (n : ℤ) :
    OT z e (-n-1)=OT z e n := by
  unfold OT
  rw [tri_reflect,show (2*(-n-1)+1)^2=(2*n+1)^2 by ring]

private lemma OP_reflect (z : ℝ) (d : ℕ) (e : ℝ) (p : ℤ × ℤ) :
    OP z d e (tcParity (1,p)) =
      OP z d e (tcParity (0,reflectPair p)) := by
  rcases p with ⟨s,t⟩
  change OT z e (s+t+1)*OT (z^d) e (s-t) =
    OT z e (t+(s+1)+0)*OT (z^d) e (t-(s+1))
  rw [show t+(s+1)+0=s+t+1 by ring,
    show t-(s+1)= -(s-t)-1 by ring,OT_reflect]

private lemma OP_even_sum (z : ℝ) (d : ℕ) (e : ℝ)
    (hw : Summable (OP z d e)) :
    (∑' p : ℤ × ℤ, OP z d e p) =
      2*(∑' p : ℤ × ℤ, OP z d e (tcParity (0,p))) := by
  have h := sum_split tcParity (OP z d e) hw
  have h1 : (∑' p : ℤ × ℤ, OP z d e (tcParity (1,p))) =
      ∑' p : ℤ × ℤ, OP z d e (tcParity (0,p)) := by
    calc
      _ = ∑' p : ℤ × ℤ, OP z d e (tcParity (0,reflectPair p)) :=
        tsum_congr (OP_reflect z d e)
      _ = _ := reflectPair.tsum_eq (fun p : ℤ × ℤ => OP z d e (tcParity (0,p)))
  rw [h1] at h
  linarith only [h]

private lemma P_neg_square (z : ℝ) (h0 : 0 < z) (h1 : z < 1) :
    P z (-1)^2 = 2*thetaTwo (z^8)*thetaFour (z^8) := by
  have hw := OP_hasSum z 1 (-1) h0 h1 (by decide) (Or.inr rfl)
  have h := OP_even_sum z 1 (-1) hw.summable
  rw [hw.tsum_eq] at h
  simp only [pow_one] at h
  have hf := tc_pair_hasSum
    (P_hasSum (z^2) 1 (pow_pos h0 _) (pow_disk z h0 h1 2 (by decide)) (Or.inl rfl))
    (tc_hasC (z^8) (pow_pos h0 _) (pow_disk z h0 h1 8 (by decide)))
  have heq : (∑' p : ℤ × ℤ, OP z 1 (-1) (tcParity (0,p))) =
      ∑' p : ℤ × ℤ, OT (z^2) 1 p.1*tcC (z^8) p.2 := by
    apply tsum_congr
    rintro ⟨s,t⟩
    change OP z 1 (-1) (s+t+0,s-t) =
      OT (z^2) 1 s * tcC (z^8) t
    simp only [add_zero]
    rw [OP_eval z 1 (-1) h0.ne' (by norm_num),tri_even_lane]
    norm_num only [Nat.cast_one,one_mul]
    unfold OT tcC
    rw [one_zpow,one_mul,pow_int,pow_int]
    norm_num only [Nat.cast_ofNat]
    rw [show (2*(s+t)+1)^2+(2*(s-t)+1)^2 =
        2*(2*s+1)^2+8*t^2 by ring, zpow_add₀ h0.ne'] <;> ring
  rw [heq,hf.tsum_eq,P_one (z^2) (pow_pos h0 _),
    show (z^2)^4=z^8 by ring] at h
  nlinarith only [h]

/-- Integer-square lanes at the nome z^16. -/
private noncomputable def IP (z e : ℝ) (p : ℤ × ℤ) : ℝ :=
  (e^p.1*(z^16)^(p.1^2)) *
    (e^p.2*((z^16)^15)^(p.2^2))

private lemma IP_eval (z e : ℝ) (hz : z ≠ 0) (he : e ≠ 0) (m n : ℤ) :
    IP z e (m,n) =
      e^(m+n)*z^(16*(m^2+15*n^2)) := by
  unfold IP
  calc
    _ = (e^m*e^n)*((z^16)^(m^2)*((z^16)^15)^(n^2)) := by ring
    _ = _ := by
      rw [← zpow_add₀ he,pow_int (z^16) 15,
        ← zpow_add₀ (pow_ne_zero 16 hz),pow_int]
      norm_num only [Nat.cast_ofNat]

private noncomputable def W (z : ℝ) (p : ℤ × ℤ) : ℝ :=
  OP z 15 1 p + OP z 15 (-1) p

private noncomputable def L (z : ℝ) (p : ℤ × ℤ) : ℝ :=
  OP z 15 1 (tcParity (0,(p.1,2*p.2)))

private lemma W_reflect (z : ℝ) (p : ℤ × ℤ) :
    W z (tcParity (1,p))=W z (tcParity (0,reflectPair p)) := by
  unfold W
  rw [OP_reflect,OP_reflect]

private lemma W_even (z : ℝ) (hz : z ≠ 0) (s t : ℤ) :
    W z (tcParity (0,(s,t))) =
      (1+(-1:ℝ)^t)*OP z 15 1 (tcParity (0,(s,t))) := by
  change OP z 15 1 (s+t+0,s-t)+OP z 15 (-1) (s+t+0,s-t)=
    (1+(-1:ℝ)^t)*OP z 15 1 (s+t+0,s-t)
  simp only [add_zero]
  rw [OP_eval z 15 1 hz one_ne_zero,OP_eval z 15 (-1) hz (by norm_num),
    tri_even_lane,one_zpow,one_mul]
  ring

private lemma W_lane_even (z : ℝ) (hz : z ≠ 0) (p : ℤ × ℤ) :
    W z (tcParity (0,parityY (0,p)))=2*L z p := by
  rcases p with ⟨s,t⟩
  change W z (tcParity (0,(s,2*t+0)))=_
  rw [add_zero,W_even z hz,negOne_double]
  norm_num [L]

private lemma W_lane_odd (z : ℝ) (hz : z ≠ 0) (p : ℤ × ℤ) :
    W z (tcParity (0,parityY (1,p)))=0 := by
  rcases p with ⟨s,t⟩
  change W z (tcParity (0,(s,2*t+1)))=0
  rw [W_even z hz,zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0),
    negOne_double,zpow_one]
  norm_num

/-- Two unimodular shears, matching the two residue classes of x-y mod 16. -/
private def shear (j : ℤ) : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.1-3*p.2-2*j,p.1-4*p.2-2*j)
  invFun p := (4*p.1-3*p.2+2*j,p.1-p.2)
  left_inv p := by rcases p with ⟨s,t⟩; apply Prod.ext <;> dsimp <;> ring
  right_inv p := by rcases p with ⟨s,t⟩; apply Prod.ext <;> dsimp <;> ring

private lemma L_even (z : ℝ) (hz : z ≠ 0) (p : ℤ × ℤ) :
    L z (parityY (0,p)) = IP z 1 (tcParity (1,shear 0 p)) := by
  rcases p with ⟨s,t⟩
  change OP z 15 1 (s+2*(2*t+0)+0,s-2*(2*t+0)) =
    IP z 1 ((s-3*t-2*0)+(s-4*t-2*0)+1,
      (s-3*t-2*0)-(s-4*t-2*0))
  rw [OP_eval z 15 1 hz one_ne_zero,IP_eval z 1 hz one_ne_zero]
  simp only [one_zpow,one_mul]
  congr 1 <;> ring

private lemma L_odd (z : ℝ) (hz : z ≠ 0) (p : ℤ × ℤ) :
    L z (parityY (1,p)) = OP (z^4) 15 1 (tcParity (1,shear 1 p)) := by
  rcases p with ⟨s,t⟩
  change OP z 15 1 (s+2*(2*t+1)+0,s-2*(2*t+1)) =
    OP (z^4) 15 1 ((s-3*t-2*1)+(s-4*t-2*1)+1,
      (s-3*t-2*1)-(s-4*t-2*1))
  rw [OP_eval z 15 1 hz one_ne_zero,
    OP_eval (z^4) 15 1 (pow_ne_zero _ hz) one_ne_zero]
  simp only [one_zpow,one_mul]
  rw [pow_int]
  congr 1 <;> ring

private lemma IP_sign (z : ℝ) (hz : z ≠ 0) (j : Fin 2) (p : ℤ × ℤ) :
    IP z (-1) (tcParity (j,p)) =
      (-1:ℝ)^(j.val:ℤ)*IP z 1 (tcParity (j,p)) := by
  rcases p with ⟨s,t⟩
  change IP z (-1) (s+t+(j.val:ℤ),s-t) =
    (-1:ℝ)^(j.val:ℤ)*IP z 1 (s+t+(j.val:ℤ),s-t)
  rw [IP_eval z (-1) hz (by norm_num),IP_eval z 1 hz one_ne_zero,
    one_zpow,one_mul,
    show s+t+(j.val:ℤ)+(s-t)=2*s+(j.val:ℤ) by ring,
    zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0),negOne_double,one_mul]

set_option maxHeartbeats 2000000 in
/-- Degree 15, one-sided theta relation. Every sum is absolutely summable;
the residue decomposition is implemented by explicit equivalences. -/
private theorem theta15 (z : ℝ) (h0 : 0 < z) (h1 : z < 1) :
    P z 1 * P (z^15) 1 + P z (-1)*P (z^15) (-1) =
      2*(thetaThree (z^16)*thetaThree ((z^16)^15) -
        thetaFour (z^16)*thetaFour ((z^16)^15) +
        thetaTwo (z^16)*thetaTwo ((z^16)^15)) := by
  have hpos (d : ℕ) : 0 < z^d := pow_pos h0 _
  have hlt (d : ℕ) (hd : d ≠ 0) : z^d < 1 := pow_disk z h0 h1 d hd
  have hq0 := hpos 16
  have hq1 := hlt 16 (by decide)
  have hr0 : 0 < (z^16)^15 := pow_pos hq0 _
  have hr1 : (z^16)^15 < 1 := pow_disk _ hq0 hq1 15 (by decide)
  have hI : HasSum (IP z 1)
      (thetaThree (z^16)*thetaThree ((z^16)^15)) := by
    have heq : IP z 1 = (fun p : ℤ × ℤ =>
        tcA (z^16) p.1 * tcA ((z^16)^15) p.2) := by
      funext p
      simp only [IP,one_zpow,one_mul,tcA]
    rw [heq]
    exact tc_pair_hasSum (tc_hasA (z^16) hq0 hq1)
      (tc_hasA ((z^16)^15) hr0 hr1)
  have hJ : HasSum (IP z (-1))
      (thetaFour (z^16)*thetaFour ((z^16)^15)) :=
    tc_pair_hasSum (tc_hasC (z^16) hq0 hq1)
      (tc_hasC ((z^16)^15) hr0 hr1)
  have hH : HasSum (OP (z^4) 15 1)
      (thetaTwo (z^16)*thetaTwo ((z^16)^15)) := by
    have h := OP_hasSum (z^4) 15 1 (hpos 4) (hlt 4 (by decide))
      (by decide) (Or.inl rfl)
    rw [P_one (z^4) (hpos 4),P_one ((z^4)^15) (pow_pos (hpos 4) _),
      show (z^4)^4=z^16 by ring,
      show ((z^4)^15)^4=(z^16)^15 by
        simp only [← pow_mul] <;> norm_num] at h
    exact h
  have hw : HasSum (W z) (P z 1*P (z^15) 1+P z (-1)*P (z^15) (-1)) :=
    (OP_hasSum z 15 1 h0 h1 (by decide) (Or.inl rfl)).add
      (OP_hasSum z 15 (-1) h0 h1 (by decide) (Or.inr rfl))
  have hW := sum_split tcParity (W z) hw.summable
  rw [hw.tsum_eq] at hW
  have hWref : (∑' p : ℤ × ℤ, W z (tcParity (1,p))) =
      ∑' p : ℤ × ℤ, W z (tcParity (0,p)) := by
    calc
      _ = ∑' p : ℤ × ℤ, W z (tcParity (0,reflectPair p)) :=
        tsum_congr (W_reflect z)
      _ = _ := reflectPair.tsum_eq (fun p : ℤ × ℤ => W z (tcParity (0,p)))
  rw [hWref] at hW
  have hwe := lane_summable tcParity (W z) hw.summable 0
  have hW2 := sum_split parityY (fun p => W z (tcParity (0,p))) hwe
  have hWe0 : (∑' p : ℤ × ℤ, W z (tcParity (0,parityY (0,p)))) =
      2*(∑' p : ℤ × ℤ, L z p) := by
    rw [← tsum_mul_left]
    exact tsum_congr (W_lane_even z h0.ne')
  have hWe1 : (∑' p : ℤ × ℤ, W z (tcParity (0,parityY (1,p)))) = 0 := by
    calc
      _ = ∑' _ : ℤ × ℤ, (0:ℝ) := tsum_congr (W_lane_odd z h0.ne')
      _ = _ := by simp
  rw [hWe0,hWe1,add_zero] at hW2
  have hL : Summable (L z) := by
    have hh := lane_summable parityY (fun p => W z (tcParity (0,p))) hwe 0
    have heq : (fun p : ℤ × ℤ => W z (tcParity (0,parityY (0,p)))) =
        fun p => 2*L z p := funext (W_lane_even z h0.ne')
    rw [heq] at hh
    have h' := hh.mul_left (1/2:ℝ)
    simpa only [← mul_assoc,show (1/2:ℝ)*2=1 by norm_num,one_mul] using h'
  have hLsp := sum_split parityY (L z) hL
  have hL0 : (∑' p : ℤ × ℤ, L z (parityY (0,p))) =
      ∑' p : ℤ × ℤ, IP z 1 (tcParity (1,p)) := by
    calc
      _ = ∑' p : ℤ × ℤ, IP z 1 (tcParity (1,shear 0 p)) :=
        tsum_congr (L_even z h0.ne')
      _ = _ := (shear 0).tsum_eq (fun p : ℤ × ℤ => IP z 1 (tcParity (1,p)))
  have hL1 : (∑' p : ℤ × ℤ, L z (parityY (1,p))) =
      ∑' p : ℤ × ℤ, OP (z^4) 15 1 (tcParity (1,p)) := by
    calc
      _ = ∑' p : ℤ × ℤ, OP (z^4) 15 1 (tcParity (1,shear 1 p)) :=
        tsum_congr (L_odd z h0.ne')
      _ = _ := (shear 1).tsum_eq (fun p : ℤ × ℤ => OP (z^4) 15 1 (tcParity (1,p)))
  rw [hL0,hL1] at hLsp
  have hIsp := sum_split tcParity (IP z 1) hI.summable
  rw [hI.tsum_eq] at hIsp
  have hJsp := sum_split tcParity (IP z (-1)) hJ.summable
  rw [hJ.tsum_eq] at hJsp
  have hJ0 : (∑' p : ℤ × ℤ, IP z (-1) (tcParity (0,p))) =
      ∑' p : ℤ × ℤ, IP z 1 (tcParity (0,p)) := by
    apply tsum_congr
    intro p
    simpa using IP_sign z h0.ne' 0 p
  have hJ1 : (∑' p : ℤ × ℤ, IP z (-1) (tcParity (1,p))) =
      -(∑' p : ℤ × ℤ, IP z 1 (tcParity (1,p))) := by
    calc
      _ = ∑' p : ℤ × ℤ, (-IP z 1 (tcParity (1,p))) := by
        apply tsum_congr
        intro p
        simpa using IP_sign z h0.ne' 1 p
      _ = _ := tsum_neg
  rw [hJ0,hJ1] at hJsp
  have hHsp := sum_split tcParity (OP (z^4) 15 1) hH.summable
  rw [hH.tsum_eq] at hHsp
  have hHr : (∑' p : ℤ × ℤ, OP (z^4) 15 1 (tcParity (1,p))) =
      ∑' p : ℤ × ℤ, OP (z^4) 15 1 (tcParity (0,p)) := by
    calc
      _ = ∑' p : ℤ × ℤ, OP (z^4) 15 1 (tcParity (0,reflectPair p)) :=
        tsum_congr (OP_reflect (z^4) 15 1)
      _ = _ := reflectPair.tsum_eq (fun p : ℤ × ℤ => OP (z^4) 15 1 (tcParity (0,p)))
  -- Retain the odd half-integer lane in the closing linear combination.
  rw [← hHr] at hHsp
  rw [hW2,hLsp] at hW
  linear_combination hW-2*hIsp+2*hJsp-2*hHsp

/-! Transport of the analytic nome and the two positive radical lanes. -/

private lemma K_bridge (x : ℝ) (hx : 0 ≤ x) :
    K x = completeEllipticK (Real.sqrt x) := by
  unfold K completeEllipticK
  rw [Real.sq_sqrt hx]

private lemma nome_bridge (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    ellipticNome (Real.sqrt x) = nome x := by
  unfold ellipticNome ratioNome nome
  rw [show RNotes.PartI.Chapter05.ClassInvariantDefs.compl (Real.sqrt x) = Real.sqrt (1-x) by
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt hx0.le],
    ← K_bridge (1-x) (by linarith), ← K_bridge x hx0.le]
  congr 1 <;> ring

private theorem parameter_data (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    let q := nome x
    0 < q ∧ q < 1 ∧
      Real.sqrt x = thetaTwo q^2/thetaThree q^2 ∧
      Real.sqrt (1-x) = thetaFour q^2/thetaThree q^2 ∧ 0 < K x := by
  have hk0 := Real.sqrt_pos.2 hx0
  have hk1 : Real.sqrt x < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hx0.le hx1
  have h := elliptic_nome_uniformization (Real.sqrt x) hk0 hk1
  dsimp only at h
  rw [nome_bridge x hx0 hx1] at h
  obtain ⟨hq0,hq1,hk,hc,hK⟩ := h
  unfold thetaModulus at hk
  unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl thetaComplement at hc
  rw [Real.sq_sqrt hx0.le] at hc
  refine ⟨hq0,hq1,hk,hc,?_⟩
  rw [K_bridge x hx0.le,hK]
  exact mul_pos (div_pos Real.pi_pos (by norm_num))
    (pow_pos (theta_constants_pos _ hq0 hq1).2.1 _)

private lemma fourth_root (x : ℝ) (hx : 0 ≤ x) :
    rp (x^4) (1/4) = x := by
  unfold rp
  have hh := (Real.rpow_natCast_mul hx 4 ((1:ℝ)/4)).symm
  rw [show ((4:ℕ):ℝ)*((1:ℝ)/4)=1 by norm_num,Real.rpow_one] at hh
  exact hh

private lemma root16_pow4 (x : ℝ) (hx : 0 ≤ x) :
    (rp x (1/16))^4 = rp x (1/4) := by
  unfold rp
  have hh := (Real.rpow_mul_natCast hx ((1:ℝ)/16) 4).symm
  rw [show ((1:ℝ)/16)*((4:ℕ):ℝ)=1/4 by norm_num] at hh
  exact hh

private lemma root4_pow4 (x : ℝ) (hx : 0 ≤ x) :
    (rp x (1/4))^4=x := by
  unfold rp
  have hh := (Real.rpow_mul_natCast hx ((1:ℝ)/4) 4).symm
  rw [show ((1:ℝ)/4)*((4:ℕ):ℝ)=1 by norm_num,Real.rpow_one] at hh
  exact hh

private lemma fourth_inj (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y)
    (h : x^4=y^4) : x=y := by
  have hsum : 0 < x+y := by positivity
  have hsq : 0 < x^2+y^2 := by positivity
  have he : (x-y)*(x+y)*(x^2+y^2)=0 := by
    linear_combination h
  have hxy := (mul_eq_zero.mp he).resolve_right hsq.ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hxy).resolve_right hsum.ne')

private lemma lane_fourth (z x : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (hx : Real.sqrt x=thetaTwo (z^16)^2/thetaThree (z^16)^2) :
    P z 1 ^4=8*thetaTwo (z^16)*thetaThree (z^16)^3*(1+Real.sqrt x) ∧
    P z (-1)^4=8*thetaTwo (z^16)*thetaThree (z^16)^3*(1-Real.sqrt x) := by
  have h4 := theta_duplication (z^4) (pow_pos hz0 _)
    (pow_disk z hz0 hz1 4 (by decide))
  have h8 := theta_duplication (z^8) (pow_pos hz0 _)
    (pow_disk z hz0 hz1 8 (by decide))
  rw [show (z^4)^2=z^8 by ring] at h4
  rw [show (z^8)^2=z^16 by ring] at h8
  obtain ⟨h3,hc,h2⟩ := h8
  have h3pos := (theta_constants_pos (z^16) (pow_pos hz0 _)
    (pow_disk z hz0 hz1 16 (by decide))).2.1
  have hp : P z 1 ^2 = 2*thetaTwo (z^8)*thetaThree (z^8) := by
    rw [P_one z hz0]
    exact h4.2.2
  have hm := P_neg_square z hz0 hz1
  constructor
  · calc
      _ = (P z 1 ^2)^2 := by ring
      _ = 4*thetaTwo (z^8)^2*thetaThree (z^8)^2 := by rw [hp]; ring
      _ = _ := by rw [h2,h3,hx]; field_simp [h3pos.ne'] <;> ring
  · calc
      _ = (P z (-1)^2)^2 := by ring
      _ = 4*thetaTwo (z^8)^2*thetaFour (z^8)^2 := by rw [hm]; ring
      _ = _ := by rw [h2,hc,hx]; field_simp [h3pos.ne'] <;> ring

private lemma radical_lane (a b w v A B C D U V : ℝ)
    (ha : 0 ≤ a*b) (hw : 0 ≤ w*v)
    (hB : 0 < B) (hD : 0 < D) (hU : 0 < U) (hV : 0 < V)
    (hroot : rp (a*b) (1/4)=A*C/(B*D))
    (hU4 : U^4=8*A*B^3*w) (hV4 : V^4=8*C*D^3*v) :
    Real.sqrt 2*(rp (a*b) (1/16)*rp (w*v) (1/4)) =
      U*V/(2*(B*D)) := by
  let l := Real.sqrt 2*(rp (a*b) (1/16)*rp (w*v) (1/4))
  let r := U*V/(2*(B*D))
  have hl : 0 ≤ l := by
    dsimp [l,rp]
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hw _))
  have hr : 0 < r := by dsimp [r]; positivity
  apply fourth_inj l r hl hr
  have hs : (Real.sqrt 2)^4=4 := by
    rw [show (Real.sqrt 2)^4=((Real.sqrt 2)^2)^2 by ring,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hl4 : l^4=4*(A*C/(B*D))*(w*v) := by
    dsimp only [l]
    rw [mul_pow,mul_pow,hs,root16_pow4 _ ha,root4_pow4 _ hw,hroot] <;> ring
  have hr4 : r^4=4*(A*C/(B*D))*(w*v) := by
    dsimp only [r]
    rw [div_pow,mul_pow,hU4,hV4]
    field_simp [hB.ne',hD.ne'] <;> ring
  exact hl4.trans hr4.symm

private noncomputable def firstLane (a b : ℝ) : ℝ :=
  rp (a*b) (1/16)*
    (rp ((1+Real.sqrt a)*(1+Real.sqrt b)) (1/4)+
      rp ((1-Real.sqrt a)*(1-Real.sqrt b)) (1/4))

private theorem one_side (a b : ℝ) (h : Degree 15 a b) :
    Real.sqrt 2*firstLane a b =
      1+rp (a*b) (1/4)-rp ((1-a)*(1-b)) (1/4) := by
  rcases h with ⟨ha0,ha1,hb0,hb1,hn⟩
  obtain ⟨hq0,hq1,ha,hac,_⟩ := parameter_data a ha0 ha1
  obtain ⟨hr0,hr1,hb,hbc,_⟩ := parameter_data b hb0 hb1
  let q := nome a
  let r := nome b
  let z := q^((1:ℝ)/16)
  let t := z^15
  have hz0 : 0 < z := Real.rpow_pos_of_pos hq0 _
  have hz1 : z < 1 := Real.rpow_lt_one hq0.le hq1 (by norm_num)
  have ht0 : 0 < t := pow_pos hz0 _
  have ht1 : t < 1 := pow_disk z hz0 hz1 15 (by decide)
  have hzq : z^16=q := by
    have hh := (Real.rpow_mul_natCast (show 0 ≤ q from hq0.le) ((1:ℝ)/16) 16).symm
    rw [show ((1:ℝ)/16)*((16:ℕ):ℝ)=1 by norm_num,Real.rpow_one] at hh
    exact hh
  have htr : t^16=r := by
    change r=q^15 at hn
    calc
      t^16=(z^16)^15 := by
        dsimp only [t]
        rw [← pow_mul,← pow_mul] <;> norm_num
      _ = r := by rw [hzq,hn]
  change Real.sqrt a=thetaTwo q^2/thetaThree q^2 at ha
  change Real.sqrt (1-a)=thetaFour q^2/thetaThree q^2 at hac
  change Real.sqrt b=thetaTwo r^2/thetaThree r^2 at hb
  change Real.sqrt (1-b)=thetaFour r^2/thetaThree r^2 at hbc
  let A := thetaTwo q
  let B := thetaThree q
  let C := thetaTwo r
  let D := thetaThree r
  let E := thetaFour q
  let F := thetaFour r
  obtain ⟨hA,hB,hE⟩ := theta_constants_pos q hq0 hq1
  obtain ⟨hC,hD,hF⟩ := theta_constants_pos r hr0 hr1
  have ha4 : a=(A/B)^4 := by
    calc
      a=(Real.sqrt a)^2 := (Real.sq_sqrt ha0.le).symm
      _ = _ := by rw [ha]; dsimp [A,B]; field_simp [hB.ne'] <;> ring
  have hb4 : b=(C/D)^4 := by
    calc
      b=(Real.sqrt b)^2 := (Real.sq_sqrt hb0.le).symm
      _ = _ := by rw [hb]; dsimp [C,D]; field_simp [hD.ne'] <;> ring
  have hac4 : 1-a=(E/B)^4 := by
    calc
      1-a=(Real.sqrt (1-a))^2 := (Real.sq_sqrt (by linarith)).symm
      _ = _ := by rw [hac]; dsimp [E,B]; field_simp [hB.ne'] <;> ring
  have hbc4 : 1-b=(F/D)^4 := by
    calc
      1-b=(Real.sqrt (1-b))^2 := (Real.sq_sqrt (by linarith)).symm
      _ = _ := by rw [hbc]; dsimp [F,D]; field_simp [hD.ne'] <;> ring
  have hroot : rp (a*b) (1/4)=A*C/(B*D) := by
    rw [ha4,hb4,← mul_pow,div_mul_div_comm]
    exact fourth_root _ (by positivity)
  have hrootc : rp ((1-a)*(1-b)) (1/4)=E*F/(B*D) := by
    rw [hac4,hbc4,← mul_pow,div_mul_div_comm]
    exact fourth_root _ (by positivity)
  have hz4 := lane_fourth z a hz0 hz1 (by rw [hzq]; exact ha)
  have ht4 := lane_fourth t b ht0 ht1 (by rw [htr]; exact hb)
  rw [hzq] at hz4
  rw [htr] at ht4
  have hpa : 0 < P z 1 := by
    rw [P_one z hz0]
    exact (theta_constants_pos _ (pow_pos hz0 _) (pow_disk z hz0 hz1 4 (by decide))).1
  have hpb : 0 < P t 1 := by
    rw [P_one t ht0]
    exact (theta_constants_pos _ (pow_pos ht0 _) (pow_disk t ht0 ht1 4 (by decide))).1
  have hma := P_neg_pos z hz0 hz1
  have hmb := P_neg_pos t ht0 ht1
  have hsa : Real.sqrt a < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt ha0.le ha1
  have hsb : Real.sqrt b < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hb0.le hb1
  have hp := radical_lane a b (1+Real.sqrt a) (1+Real.sqrt b)
    A B C D (P z 1) (P t 1) (by positivity) (by positivity)
    hB hD hpa hpb hroot hz4.1 ht4.1
  have hm := radical_lane a b (1-Real.sqrt a) (1-Real.sqrt b)
    A B C D (P z (-1)) (P t (-1)) (by positivity)
    (mul_nonneg (sub_nonneg.mpr hsa.le) (sub_nonneg.mpr hsb.le))
    hB hD hma hmb hroot hz4.2 ht4.2
  have hth := theta15 z hz0 hz1
  have hqr : q^15=r := by exact hn.symm
  rw [hzq,hqr] at hth
  change P z 1*P t 1+P z (-1)*P t (-1)=2*(B*D-E*F+A*C) at hth
  unfold firstLane
  calc
    _ = Real.sqrt 2*(rp (a*b) (1/16)*rp ((1+Real.sqrt a)*(1+Real.sqrt b)) (1/4))+
        Real.sqrt 2*(rp (a*b) (1/16)*rp ((1-Real.sqrt a)*(1-Real.sqrt b)) (1/4)) := by ring
    _ = _ := by
      rw [hp,hm,hroot,hrootc,← add_div,hth]
      have hBn : B ≠ 0 := hB.ne'
      have hDn : D ≠ 0 := hD.ne'
      field_simp [hBn,hDn] <;> ring

private theorem reciprocal_degree (a b : ℝ) (h : Degree 15 a b) :
    Degree 15 (1-b) (1-a) := by
  rcases h with ⟨ha0,ha1,hb0,hb1,hn⟩
  have hac0 : 0 < 1-a := by linarith
  have hac1 : 1-a < 1 := by linarith
  have hbc0 : 0 < 1-b := by linarith
  have hbc1 : 1-b < 1 := by linarith
  have hKa := (parameter_data a ha0 ha1).2.2.2.2
  have hKb := (parameter_data b hb0 hb1).2.2.2.2
  have hKca := (parameter_data (1-a) hac0 hac1).2.2.2.2
  have hKcb := (parameter_data (1-b) hbc0 hbc1).2.2.2.2
  unfold nome at hn
  rw [← Real.exp_nat_mul] at hn
  have he := Real.exp_injective hn
  have hratio : K (1-b)/K b = 15*(K (1-a)/K a) := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr Real.pi_ne_zero)
    calc
      (-Real.pi)*(K (1-b)/K b) =
          (15:ℝ)*((-Real.pi)*(K (1-a)/K a)) := by
        simpa only [Nat.cast_ofNat,mul_div_assoc] using he
      _ = _ := by ring
  have hprod : K (1-b)*K a = 15*K (1-a)*K b := by
    field_simp [hKa.ne',hKb.ne'] at hratio
    nlinarith only [hratio]
  have hc : K a / K (1-a) = 15*(K b/K (1-b)) := by
    field_simp [hKca.ne',hKcb.ne']
    nlinarith only [hprod]
  refine ⟨hbc0,hbc1,hac0,hac1,?_⟩
  unfold nome
  rw [show 1-(1-a)=a by ring,show 1-(1-b)=b by ring,← Real.exp_nat_mul]
  congr 1
  rw [mul_div_assoc,hc]
  ring

/-- Entry 17.3.12: `e17312` holds for all parameters. -/
theorem entry_17_3_12 (a b : ℝ) : RNotes.PartI.Chapter17.e17312 a b := by
  unfold RNotes.PartI.Chapter17.e17312
  intro h
  have h1 := one_side a b h
  have h2 := one_side (1-b) (1-a) (reciprocal_degree a b h)
  unfold firstLane at h1 h2
  have h2' :
      Real.sqrt 2*(rp ((1-a)*(1-b)) (1/16)*
        (rp ((1+Real.sqrt (1-a))*(1+Real.sqrt (1-b))) (1/4)+
          rp ((1-Real.sqrt (1-a))*(1-Real.sqrt (1-b))) (1/4))) =
        1+rp ((1-a)*(1-b)) (1/4)-rp (a*b) (1/4) := by
    simpa only [show 1-(1-a)=a by ring,show 1-(1-b)=b by ring,mul_comm] using h2
  apply mul_left_cancel₀ (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).ne'
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  linear_combination h1+h2'-hs

end RNotes.PartI.Chapter17.Entry_17_3_12


