-- Prove2me | Definitions.hex_8b.hex_be.Def_RNotes_PartI_Chapter17_Entry_17_3_3
-- name    : RNotes_PartI_Chapter17_Entry_17_3_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T22:14:36.729999+00:00
-- url     : https://prove2.me/theorems/8bbe0a86-3508-50cd-82f9-3087bbd72ecc
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_3_3
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_3_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_3_3 of the rnote repository at 163a232e.

import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_66.hex_e0.Def_RNotes_PartI_Chapter17_Entry_17_3_1
import Definitions.hex_71.hex_70.Def_RNotes_PartI_Chapter17_Entry_17_3_2
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 17.3.3

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 17.3.3.
The statement is the proposition `RNotes.PartI.Chapter17.e17303` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter17.Entry_17_3_3

open RNotes RNotes.PartI.Chapter17

open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ClassInvariantBridge
open RNotes.PartI.Chapter05.ThetaConstants

private theorem K_sqrt (a : ℝ) (ha : 0 ≤ a) :
    completeEllipticK (Real.sqrt a) = K a := by
  simp only [completeEllipticK,K,Real.sq_sqrt ha]

private theorem nome_eq (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    ellipticNome (Real.sqrt a) = nome a := by
  have hc : RNotes.PartI.Chapter05.ClassInvariantDefs.compl (Real.sqrt a) =
      Real.sqrt (1-a) := by
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt ha]
  rw [ellipticNome,hc,K_sqrt a ha,K_sqrt (1-a) (sub_nonneg.mpr ha1)]
  unfold ratioNome nome
  congr 1
  ring

/-- Produce an intermediate parameter using the public inverse-period theorem. -/
private theorem degree_two_exists (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ d : ℝ, Degree 2 a d := by
  let k := Real.sqrt a
  have hk0 : 0 < k := Real.sqrt_pos.2 ha0
  have hk1 : k < 1 := by
    change Real.sqrt a < 1
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt ha0.le ha1
  let r := completeEllipticK (RNotes.PartI.Chapter05.ClassInvariantDefs.compl k) /
    completeEllipticK k
  have hu := elliptic_nome_uniformization k hk0 hk1
  dsimp only at hu
  have hre : Real.exp (-Real.pi*r) < 1 := by
    change ellipticNome k < 1
    exact hu.2.1
  have hrneg : -Real.pi*r < 0 := Real.exp_lt_one_iff.mp hre
  have hr : 0 < r := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.mpr Real.pi_pos.le) hn)) hrneg
  have hr2 : 0 < 2*r := by positivity
  have hq0 : 0 < ratioNome (2*r) := Real.exp_pos _
  have hq1 : ratioNome (2*r) < 1 := by
    unfold ratioNome
    exact Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hr2)
  let l := thetaModulus (ratioNome (2*r))
  obtain ⟨hl0,hl1,_⟩ := theta_modulus_properties (ratioNome (2*r)) hq0 hq1
  change 0 < l at hl0
  change l < 1 at hl1
  let d := l^2
  have hd0 : 0 < d := pow_pos hl0 2
  have hd1 : d < 1 := pow_lt_one₀ hl0.le hl1 (by decide)
  have hld : Real.sqrt d = l := Real.sqrt_sq hl0.le
  have hperiod : completeEllipticK (RNotes.PartI.Chapter05.ClassInvariantDefs.compl l) /
      completeEllipticK l = 2*r :=
    thetaModulus_period_ratio (2*r) hr2
  refine ⟨d,ha0,ha1,hd0,hd1,?_⟩
  rw [← nome_eq d hd0.le hd1.le,← nome_eq a ha0.le ha1.le,hld]
  change ellipticNome l = (ellipticNome k)^2
  unfold ellipticNome
  rw [hperiod]
  change ratioNome (2*r) = (ratioNome r)^2
  unfold ratioNome
  rw [← Real.exp_nat_mul]
  congr 1 <;> norm_num <;> ring

private theorem fourth_root_eq (z : ℝ) (hz : 0 ≤ z) :
    rp z (1/4) = Real.sqrt (Real.sqrt z) := by
  unfold rp
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hz]
  norm_num

private theorem fourth_root_lt_one (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Real.sqrt (Real.sqrt z) < 1 := by
  have h : Real.sqrt z < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hz0 hz1
  simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (Real.sqrt_nonneg z) h

private theorem equal_of_nonneg_squares {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^2 = y^2) : x = y := by
  calc
    x = Real.sqrt (x^2) := (Real.sqrt_sq hx).symm
    _ = Real.sqrt (y^2) := congrArg Real.sqrt h
    _ = y := Real.sqrt_sq hy

/-- Entry 17.3.3: `e17303` holds for all parameters. -/
theorem entry_17_3_3 (a b : ℝ) : RNotes.PartI.Chapter17.e17303 a b := by
  unfold e17303
  rintro ⟨ha0,ha1,hb0,hb1,hnome⟩
  obtain ⟨d,hd⟩ := degree_two_exists a ha0 ha1
  have hd' : 0<a ∧ a<1 ∧ 0<d ∧ d<1 ∧ nome d=nome a^2 := hd
  obtain ⟨_,_,hd0,hd1,hdnome⟩ := hd'
  have hdb : Degree 4 d b := by
    refine ⟨hd0,hd1,hb0,hb1,?_⟩
    calc
      nome b = nome a^8 := hnome
      _ = (nome a^2)^4 := by ring
      _ = nome d^4 := by rw [hdnome]
  let x := Real.sqrt (Real.sqrt (1-a))
  let y := Real.sqrt (Real.sqrt b)
  let z := Real.sqrt (Real.sqrt (1-d))
  let k := Real.sqrt d
  have haC : 0 < 1-a := sub_pos.mpr ha1
  have hdC : 0 < 1-d := sub_pos.mpr hd1
  have hx0 : 0 < x := Real.sqrt_pos.2 (Real.sqrt_pos.2 haC)
  have hy0 : 0 < y := Real.sqrt_pos.2 (Real.sqrt_pos.2 hb0)
  have hz0 : 0 < z := Real.sqrt_pos.2 (Real.sqrt_pos.2 hdC)
  have hx1 : x < 1 := fourth_root_lt_one _ haC.le (by linarith only [ha0])
  have hy1 : y < 1 := fourth_root_lt_one _ hb0.le hb1
  have hx2 : x^2 = Real.sqrt (1-a) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hy2 : y^2 = Real.sqrt b := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hz2 : z^2 = Real.sqrt (1-d) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hk2 : k^2 = d := Real.sq_sqrt hd0.le
  have hx4 : x^4 = 1-a := by
    calc
      _ = (x^2)^2 := by ring
      _ = _ := by rw [hx2,Real.sq_sqrt haC.le]
  have hy4 : y^4 = b := by
    calc
      _ = (y^2)^2 := by ring
      _ = _ := by rw [hy2,Real.sq_sqrt hb0.le]
  have hz4 : z^4 = 1-d := by
    calc
      _ = (z^2)^2 := by ring
      _ = _ := by rw [hz2,Real.sq_sqrt hdC.le]
  have h2 := Entry_17_3_1.entry_17_3_1 a d hd
  change (1-Real.sqrt (1-a))*(1-Real.sqrt d)=
    2*Real.sqrt (d*(1-a)) at h2
  rw [Real.sqrt_mul hd0.le,← hx2] at h2
  change (1-x^2)*(1-k)=2*(k*x^2) at h2
  have hkrel : k*(1+x^2)=1-x^2 := by
    linear_combination -h2
  have hzs : (z^2*(1+x^2))^2=(2*x)^2 := by
    calc
      _ = z^4*(1+x^2)^2 := by ring
      _ = (1-d)*(1+x^2)^2 := by rw [hz4]
      _ = (1+x^2)^2-(k*(1+x^2))^2 := by rw [← hk2]; ring
      _ = _ := by rw [hkrel]; ring
  have hzrel : z^2*(1+x^2)=2*x :=
    equal_of_nonneg_squares (by positivity) (by positivity) hzs
  have hrootprod : rp (b*(1-d)) (1/4)=y*z := by
    rw [fourth_root_eq _ (mul_nonneg hb0.le hdC.le)]
    rw [Real.sqrt_mul hb0.le]
    rw [Real.sqrt_mul (Real.sqrt_nonneg b)] <;> rfl
  have h4 := Entry_17_3_2.entry_17_3_2 d b hdb
  change (1-rp (1-d) (1/4))*(1-rp b (1/4))=
    2*rp (b*(1-d)) (1/4) at h4
  rw [fourth_root_eq (1-d) hdC.le,fourth_root_eq b hb0.le,hrootprod] at h4
  change (1-z)*(1-y)=2*(y*z) at h4
  have hyrel : y*(1+z)=1-z := by
    linear_combination -h4
  have hOneY : (1-y)*(1+z)=2*z := by
    linear_combination -hyrel
  have hYsq : y*(1+z)^2=1-z^2 := by
    linear_combination (1+z)*hyrel
  have hfactor : (1-x)^2*z^2=2*x*(1-z^2) := by
    linear_combination hzrel
  have hzden : 1+z ≠ 0 := by positivity
  have hleft : ((1-x)*(1-y))^2=8*x*y := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hzden)
    calc
      _ = (1-x)^2*((1-y)*(1+z))^2 := by ring
      _ = 4*((1-x)^2*z^2) := by rw [hOneY]; ring
      _ = 8*x*(1-z^2) := by rw [hfactor]; ring
      _ = _ := by rw [← hYsq]; ring
  let u := 16*b*(1-a)
  have hu0 : 0 ≤ u :=
    mul_nonneg (mul_nonneg (by norm_num) hb0.le) haC.le
  have hu4 : u=(2*x*y)^4 := by
    dsimp only [u]
    rw [← hx4,← hy4]
    ring
  have huquarter : rp u (1/4)=2*x*y := by
    rw [hu4]
    unfold rp
    first | exact (Real.pow_rpow_inv_natCast (n := 4) (show 0 ≤ 2*x*y by positivity) (by decide))
          | (have hsimpa_aux := (Real.pow_rpow_inv_natCast (n := 4) (show 0 ≤ 2*x*y by positivity) (by decide)); simp only [one_div,Nat.cast_ofNat] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := (Real.pow_rpow_inv_natCast (n := 4) (show 0 ≤ 2*x*y by positivity) (by decide)); simp only [one_div,Nat.cast_ofNat] at hsimpa_aux ⊢; exact hsimpa_aux)
          | simpa only [one_div,Nat.cast_ofNat] using (Real.pow_rpow_inv_natCast (n := 4) (show 0 ≤ 2*x*y by positivity) (by decide))
  have husq : (rp u (1/8))^2=rp u (1/4) := by
    unfold rp
    have he : ((1:ℝ)/8)*((2:ℕ):ℝ)=(1:ℝ)/4 := by norm_num
    first | exact (Real.rpow_mul_natCast hu0 ((1:ℝ)/8) 2).symm | (have hsimpa_aux := (Real.rpow_mul_natCast hu0 ((1:ℝ)/8) 2).symm; simp only [he] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (Real.rpow_mul_natCast hu0 ((1:ℝ)/8) 2).symm; simp only [he] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa only [he] using (Real.rpow_mul_natCast hu0 ((1:ℝ)/8) 2).symm
  have hright : (2*rp u (1/8))^2=8*x*y := by
    rw [mul_pow,husq,huquarter]
    ring
  rw [fourth_root_eq (1-a) haC.le,fourth_root_eq b hb0.le]
  change (1-x)*(1-y)=2*rp u (1/8)
  apply equal_of_nonneg_squares
    (mul_nonneg (sub_nonneg.mpr hx1.le) (sub_nonneg.mpr hy1.le))
  · exact mul_nonneg (by norm_num) (Real.rpow_nonneg hu0 _)
  · exact hleft.trans hright.symm

end RNotes.PartI.Chapter17.Entry_17_3_3


