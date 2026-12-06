-- Prove2me | Definitions.hex_bd.hex_52.Def_RNotes_PartI_Chapter17_Entry_17_2_13
-- name    : RNotes_PartI_Chapter17_Entry_17_2_13
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:43:30.86567+00:00
-- url     : https://prove2.me/theorems/bd52d7ef-0e3e-5093-8e09-3c3ce941eb57
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_2_13
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_2_13` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 23 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_2_13 of the rnote repository at 70aab5fc.

import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_f5.hex_f2.Def_RNotes_PartI_Chapter02_Euler251Products
import Definitions.hex_12.hex_63.Def_RNotes_PartIII_Chapter06_EtaSTTransform
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 17.2.13

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 17.2.13.
The statement is the proposition `RNotes.PartI.Chapter17.e17213` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter17.Entry_17_2_13

open RNotes RNotes.PartI.Chapter17

open RNotes.PartI.Chapter02 (qPochR qPochR_pos)
open RNotes.PartI.Chapter02.Euler251Products (E poch_cast euler_A euler_B)
open RNotes.PartIII.Chapter06

/-! The two Euler-lattice identities and imaginary-axis eta inversion give
two homogeneous polynomial relations between eta(y), eta(2y), eta(5y),
eta(10y). Their exact elimination is the desired equation. -/

private lemma f_eq_E (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    f x = E x := by
  have h := poch_cast x x (by simpa [abs_of_pos hx0] using hx1)
  simpa only [f, Complex.ofReal_re] using (congrArg Complex.re h).symm

private lemma E_pos (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < E x :=
  qPochR_pos x x (by simpa [abs_of_pos hx0] using hx1)
    (by simpa [abs_of_pos hx0] using hx1)

private noncomputable def nome (y : ℝ) : ℝ :=
  Real.exp (-2 * Real.pi * y)

private noncomputable def g (y : ℝ) : ℝ :=
  Real.exp (-Real.pi * y / 12)

private noncomputable def etaR (y : ℝ) : ℝ :=
  g y * E (nome y)

private lemma nome_pos (y : ℝ) : 0 < nome y := Real.exp_pos _

private lemma nome_lt (y : ℝ) (hy : 0 < y) : nome y < 1 := by
  unfold nome
  exact Real.exp_lt_one_iff.mpr (by nlinarith only [mul_pos Real.pi_pos hy])

private lemma etaR_pos (y : ℝ) (hy : 0 < y) : 0 < etaR y :=
  mul_pos (Real.exp_pos _) (E_pos _ (nome_pos y) (nome_lt y hy))

private lemma nome_mul_nat (y : ℝ) (n : ℕ) :
    nome ((n : ℝ)*y) = nome y ^ n := by
  unfold nome
  rw [← Real.exp_nat_mul]
  congr 1
  ring

private lemma nome_eq_g (y : ℝ) : nome y = g y^24 := by
  unfold nome g
  rw [← Real.exp_nat_mul]
  congr 1
  ring

private lemma eta_scale (y : ℝ) (n : ℕ) :
    etaR ((n : ℝ)*y) = g y^n * E (nome y^n) := by
  have h : g ((n : ℝ)*y) = g y^n := by
    unfold g
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  unfold etaR
  rw [h, nome_mul_nat]

private lemma nome_exists (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ y : ℝ, 0 < y ∧ nome y = q := by
  let y := -Real.log q/(2*Real.pi)
  have hp : 0 < 2*Real.pi := by positivity
  refine ⟨y, div_pos (neg_pos.mpr (Real.log_neg hq0 hq1)) hp, ?_⟩
  have he : -2*Real.pi*y = Real.log q := by
    dsimp [y]
    field_simp [Real.pi_ne_zero] <;> ring
  unfold nome
  rw [he, Real.exp_log hq0]

private def iz (y : ℝ) : ℂ := (y : ℂ)*Complex.I

private lemma E_cast (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    (E x : ℂ) = EtaProductPhase.eulerProduct (x : ℂ) := by
  calc
    (E x : ℂ) = qPochhammerInfinity (x : ℂ) (x : ℂ) :=
      poch_cast x x (by simpa [abs_of_pos hx0] using hx1)
    _ = _ := by
      unfold qPochhammerInfinity EtaProductPhase.eulerProduct
      apply tprod_congr
      intro n
      simp only [qPochhammerFactor, pow_succ']

private lemma etaR_cast (y : ℝ) (hy : 0 < y) :
    (etaR y : ℂ) = ModularForm.eta (iz y) := by
  have harg1 : (Real.pi : ℂ)*Complex.I*iz y/12 =
      ((-Real.pi*y/12 : ℝ) : ℂ) := by
    unfold iz
    push_cast
    calc
      _ = (Real.pi : ℂ)*(y : ℂ)*(Complex.I*Complex.I)/12 := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  have harg2 : 2*(Real.pi : ℂ)*Complex.I*iz y =
      ((-2*Real.pi*y : ℝ) : ℂ) := by
    unfold iz
    push_cast
    calc
      _ = 2*(Real.pi : ℂ)*(y : ℂ)*(Complex.I*Complex.I) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [etaR, Complex.ofReal_mul, EtaSTTransform.eta_eq_etaProduct]
  unfold EtaProductPhase.etaProduct EtaProductPhase.q
  rw [harg1, harg2, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
  change (g y : ℂ)*(E (nome y) : ℂ) =
    (g y : ℂ)*EtaProductPhase.eulerProduct (nome y : ℂ)
  rw [E_cast _ (nome_pos y) (nome_lt y hy)]

/-- The positive-real specialization of the existing eta S law. -/
private lemma eta_inv (y : ℝ) (hy : 0 < y) :
    etaR (1/y) = Real.sqrt y * etaR y := by
  have hz : iz y ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < (iz y).im
    simpa [iz, Complex.mul_im] using hy
  have hS := EtaSTTransform.eta_S hz
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have harg : -1 / iz y = iz (1/y) := by
    unfold iz
    push_cast
    field_simp [hyC, Complex.I_ne_zero] <;> ring_nf <;>
      simp [Complex.I_sq] <;> ring
  have hmult : -Complex.I * iz y = (y : ℂ) := by
    unfold iz
    calc
      _ = -(y : ℂ)*(Complex.I*Complex.I) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  have hroot : (y : ℂ)^((1 : ℂ)/2) = ((Real.sqrt y : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hy.le]
    norm_num
  rw [harg, hmult, hroot, ← etaR_cast _ (one_div_pos.mpr hy),
    ← etaR_cast y hy, ← Complex.ofReal_mul] at hS
  exact_mod_cast hS

/-- First lattice identity in homogeneous eta normalization. -/
private lemma eta_A (y : ℝ) (hy : 0 < y) :
    etaR (5*y)*(etaR y^4*etaR (10*y)^2 -
      etaR (2*y)^2*etaR (5*y)^4) =
      -4*etaR y*etaR (2*y)*etaR (10*y)^5 := by
  let q := nome y
  let G := g y
  let X := E q
  let Y := E (q^2)
  let Z := E (q^5)
  let W := E (q^10)
  have h : Z*(X^4*W^2-Y^2*Z^4)=-4*q*X*Y*W^5 :=
    euler_A q (nome_pos y) (nome_lt y hy)
  have hq : q = G^24 := nome_eq_g y
  have ha : etaR y = G*X := rfl
  have hb : etaR (2*y) = G^2*Y := by
    simpa only [Nat.cast_ofNat] using eta_scale y 2
  have hc : etaR (5*y) = G^5*Z := by
    simpa only [Nat.cast_ofNat] using eta_scale y 5
  have hd : etaR (10*y) = G^10*W := by
    simpa only [Nat.cast_ofNat] using eta_scale y 10
  rw [ha,hb,hc,hd]
  rw [hq] at h
  linear_combination G^29*h

/-- Second lattice identity in homogeneous eta normalization. -/
private lemma eta_B (y : ℝ) (hy : 0 < y) :
    etaR (20*y)*(etaR (4*y)^4*etaR (10*y)^2 -
      etaR (20*y)^4*etaR (2*y)^2) =
      etaR (4*y)*etaR (2*y)*etaR (10*y)^5 := by
  let q := nome y
  let G := g y
  let U := E (q^4)
  let V := E (q^20)
  let Y := E (q^2)
  let W := E (q^10)
  have h : V*(U^4*W^2-q^2*V^4*Y^2)=U*Y*W^5 :=
    euler_B q (nome_pos y) (nome_lt y hy)
  have hq : q = G^24 := nome_eq_g y
  have ha : etaR (4*y) = G^4*U := by
    simpa only [Nat.cast_ofNat] using eta_scale y 4
  have hb : etaR (2*y) = G^2*Y := by
    simpa only [Nat.cast_ofNat] using eta_scale y 2
  have hc : etaR (20*y) = G^20*V := by
    simpa only [Nat.cast_ofNat] using eta_scale y 20
  have hd : etaR (10*y) = G^10*W := by
    simpa only [Nat.cast_ofNat] using eta_scale y 10
  rw [ha,hb,hc,hd]
  rw [hq] at h
  linear_combination G^56*h

/-- Apply the S transform to the second lattice identity at 1/(20y).
The factor 5 and coefficient -4 are forced by the square-root multipliers. -/
private lemma eta_C (y : ℝ) (hy : 0 < y) :
    etaR y*(etaR y^4*etaR (10*y)^2 -
      5*etaR (2*y)^2*etaR (5*y)^4) =
      -4*etaR (2*y)^5*etaR (5*y)*etaR (10*y) := by
  let t := 1/(20*y)
  have ht : 0 < t := by dsimp [t]; positivity
  have h := eta_B t ht
  have hy0 : y ≠ 0 := hy.ne'
  have h4 : 4*t=1/(5*y) := by dsimp [t]; field_simp [hy0] <;> ring
  have h2 : 2*t=1/(10*y) := by dsimp [t]; field_simp [hy0] <;> ring
  have h20 : 20*t=1/y := by dsimp [t]; field_simp [hy0] <;> ring
  have h10 : 10*t=1/(2*y) := by dsimp [t]; field_simp [hy0] <;> ring
  rw [h4,h2,h20,h10,
    eta_inv (5*y) (by positivity),
    eta_inv (10*y) (by positivity),
    eta_inv y hy,
    eta_inv (2*y) (by positivity)] at h
  let a := etaR y
  let b := etaR (2*y)
  let c := etaR (5*y)
  let d := etaR (10*y)
  let r := Real.sqrt y
  let s := Real.sqrt (2*y)
  let u := Real.sqrt (5*y)
  let v := Real.sqrt (10*y)
  have hr : r^2=y := Real.sq_sqrt hy.le
  have hs : s^2=2*y := Real.sq_sqrt (by positivity)
  have hu : u^2=5*y := Real.sq_sqrt (by positivity)
  have hv : v^2=10*y := Real.sq_sqrt (by positivity)
  have hr0 : 0 < r := Real.sqrt_pos.2 hy
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hu0 : 0 < u := Real.sqrt_pos.2 (by positivity)
  have hv0 : 0 < v := Real.sqrt_pos.2 (by positivity)
  have hroot : u*v*s=10*y*r := by
    have hsq : (u*v*s)^2=(10*y*r)^2 := by
      simp only [mul_pow, hu, hv, hs, hr]
      ring
    have hh : (u*v*s-10*y*r)*(u*v*s+10*y*r)=0 := by
      linear_combination hsq
    have hp : 0 < u*v*s+10*y*r := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hp.ne')
  change (r*a)*((u*c)^4*(s*b)^2-(r*a)^4*(v*d)^2)=
    (u*c)*(v*d)*(s*b)^5 at h
  have h4u : u^4=(5*y)^2 := by rw [show u^4=(u^2)^2 by ring,hu]
  have h4r : r^4=y^2 := by rw [show r^4=(r^2)^2 by ring,hr]
  have h5s : s^5=(2*y)^2*s := by rw [show s^5=(s^2)^2*s by ring,hs]
  have hh : (10*y^3*r)*(a*(a^4*d^2-5*b^2*c^4)+4*b^5*c*d)=0 := by
    calc
      _ = -((r*a)*((u*c)^4*(s*b)^2-(r*a)^4*(v*d)^2)-
          (u*c)*(v*d)*(s*b)^5) := by
        simp only [mul_pow,h4u,h4r,h5s,hs,hv]
        rw [show u*c*(v*d)*((2 : ℝ)^2*y^2*s*b^5)=
          (u*v*s)*((2 : ℝ)^2*y^2*c*d*b^5) by ring,hroot]
        ring
      _ = 0 := by rw [h]; ring
  have hp : 0 < 10*y^3*r := by positivity
  have hz := (mul_eq_zero.mp hh).resolve_left hp.ne'
  change a*(a^4*d^2-5*b^2*c^4)=-4*b^5*c*d
  linarith only [hz]

/-- Polynomial elimination. No root selection or modular-form bound is
needed for this step. -/
private lemma eta_elim (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hA : c*(a^4*d^2-b^2*c^4) = -4*a*b*d^5)
    (hC : a*(a^4*d^2-5*b^2*c^4) = -4*b^5*c*d) :
    (b/c)*(a/d)-5/((b/c)*(a/d)) =
      ((a/d)/(b/c))^2-(2*(b/c)/(a/d))^2 := by
  have hmul : (4*a*d^2)*
      (a^3*b^3*c*d-5*a*b*c^3*d^3-a^4*c^4+4*b^4*d^4) = 0 := by
    linear_combination c^4*hC + (4*b^3*d-5*a*c^3)*hA
  have hn : 4*a*d^2 ≠ 0 := by positivity
  have hzero := (mul_eq_zero.mp hmul).resolve_left hn
  have he :
      (b/c)*(a/d)-5/((b/c)*(a/d)) -
        (((a/d)/(b/c))^2-(2*(b/c)/(a/d))^2) =
      (a^3*b^3*c*d-5*a*b*c^3*d^3-a^4*c^4+4*b^4*d^4)/
        (a^2*b^2*c^2*d^2) := by
    field_simp [ha.ne',hb.ne',hc.ne',hd.ne'] <;> ring
  simp only [hzero, zero_div] at he
  exact sub_eq_zero.mp he

private lemma rpow_nome (y s : ℝ) :
    rp (nome y) s = Real.exp (-2*Real.pi*y*s) := by
  unfold rp nome
  exact (Real.exp_mul (-2*Real.pi*y) s).symm

/-- Exact matching of the printed normalizations with the eta quotients. -/
private lemma set4_ratios (y : ℝ) (hy : 0 < y) :
    set4u (nome y) 2 = etaR (2*y)/etaR (5*y) ∧
      set4v (nome y) 2 = etaR y/etaR (10*y) := by
  let q := nome y
  let G := g y
  have hq0 : 0 < q := nome_pos y
  have hq1 : q < 1 := nome_lt y hy
  have hG : G ≠ 0 := Real.exp_ne_zero _
  have hZ : E (q^5) ≠ 0 :=
    (E_pos _ (pow_pos hq0 _) (pow_lt_one₀ hq0.le hq1 (by decide))).ne'
  have hW : E (q^10) ≠ 0 :=
    (E_pos _ (pow_pos hq0 _) (pow_lt_one₀ hq0.le hq1 (by decide))).ne'
  have hr3 : rp q (3/24) = G^3 := by
    change rp (nome y) (3/24) = g y^3
    rw [rpow_nome, g, ← Real.exp_nat_mul]
    congr 1
    norm_num <;> ring
  have hr9 : rp q (9/24) = G^9 := by
    change rp (nome y) (9/24) = g y^9
    rw [rpow_nome, g, ← Real.exp_nat_mul]
    congr 1
    norm_num <;> ring
  have ha : etaR y = G*E q := rfl
  have hb : etaR (2*y) = G^2*E (q^2) := by
    simpa only [Nat.cast_ofNat] using eta_scale y 2
  have hc : etaR (5*y) = G^5*E (q^5) := by
    simpa only [Nat.cast_ofNat] using eta_scale y 5
  have hd : etaR (10*y) = G^10*E (q^10) := by
    simpa only [Nat.cast_ofNat] using eta_scale y 10
  have hU : set4u q 2 = f (q^2)/(rp q (3/24)*f (q^5)) := by
    norm_num [set4u]
  have hV : set4v q 2 = f q/(rp q (9/24)*f (q^10)) := by
    norm_num [set4v]
  change set4u q 2 = etaR (2*y)/etaR (5*y) ∧
    set4v q 2 = etaR y/etaR (10*y)
  constructor
  · rw [hU,hr3,
      f_eq_E (q^2) (pow_pos hq0 _) (pow_lt_one₀ hq0.le hq1 (by decide)),
      f_eq_E (q^5) (pow_pos hq0 _) (pow_lt_one₀ hq0.le hq1 (by decide)),
      hb,hc]
    field_simp [hG,hZ] <;> ring
  · rw [hV,hr9,f_eq_E q hq0 hq1,
      f_eq_E (q^10) (pow_pos hq0 _) (pow_lt_one₀ hq0.le hq1 (by decide)),
      ha,hd]
    field_simp [hG,hW] <;> ring


/-- Entry 17.2.13: `e17213` holds for all parameters. -/
theorem entry_17_2_13 (q : ℝ) : RNotes.PartI.Chapter17.e17213 q := by
  unfold e17213
  intro hq
  rcases hq with ⟨hq0,hq1⟩
  obtain ⟨y,hy,he⟩ := nome_exists q hq0 hq1
  change set4u q 2 * set4v q 2 - 5/(set4u q 2 * set4v q 2) =
    (set4v q 2 / set4u q 2)^2-(2*set4u q 2 / set4v q 2)^2
  rw [← he]
  obtain ⟨hu,hv⟩ := set4_ratios y hy
  rw [hu,hv]
  exact eta_elim
    (etaR y) (etaR (2*y)) (etaR (5*y)) (etaR (10*y))
    (etaR_pos y hy) (etaR_pos (2*y) (by positivity))
    (etaR_pos (5*y) (by positivity)) (etaR_pos (10*y) (by positivity))
    (eta_A y hy) (eta_C y hy)

end RNotes.PartI.Chapter17.Entry_17_2_13


