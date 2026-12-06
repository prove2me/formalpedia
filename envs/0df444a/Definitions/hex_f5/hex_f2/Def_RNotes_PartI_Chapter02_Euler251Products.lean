-- Prove2me | Definitions.hex_f5.hex_f2.Def_RNotes_PartI_Chapter02_Euler251Products
-- name    : RNotes_PartI_Chapter02_Euler251Products
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:41:35.298481+00:00
-- url     : https://prove2.me/theorems/f5f26a60-e1f0-5004-a2d3-23158e1d424b
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.Euler251Products
-- statement:
--   Support module `RNotes.PartI.Chapter02.Euler251Products` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 20 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.Euler251Products of the rnote repository at 70aab5fc.

import Definitions.hex_ad.hex_70.Def_RNotes_PartI_Chapter02_Euler251Lattice
import Definitions.hex_cb.hex_ff.Def_RNotes_PartI_Chapter02_QPochRLemmas

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartI.Chapter02.Euler251Products
open RNotes
open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.Euler251Lattice
open scoped BigOperators

noncomputable abbrev E (q : ℝ) : ℝ := qPochR q q
noncomputable def J (a b : ℝ) : ℝ :=
  qPochR (-a) (a*b)*qPochR (-b) (a*b)*E (a*b)

lemma pow_abs_lt (q : ℝ) (h0 : 0 < q) (h1 : q < 1)
    (n : ℕ) (hn : n ≠ 0) : |q^n| < 1 := by
  rw [abs_of_pos (pow_pos h0 _)]
  exact pow_lt_one₀ h0.le h1 hn

lemma E_ne (q : ℝ) (h0 : 0 < q) (h1 : q < 1)
    (n : ℕ) (hn : n ≠ 0) : E (q^n) ≠ 0 :=
  (qPochR_pos _ _ (pow_abs_lt q h0 h1 n hn)
    (pow_abs_lt q h0 h1 n hn)).ne'

lemma poch_cast (a b : ℝ) (hb : |b| < 1) :
    (qPochR a b : ℂ)=qPochhammerInfinity (a:ℂ) (b:ℂ) := by
  have h : HasProd (fun n : ℕ => 1-a*b^n) (qPochR a b) :=
    (qPochR_multipliable a b hb).hasProd
  have hc := h.map Complex.ofRealHom Complex.continuous_ofReal
  have hc' : HasProd (qPochhammerFactor (a:ℂ) (b:ℂ)) (qPochR a b:ℂ) := by
    first | exact hc | (have hsimpa_aux := hc; simp [Function.comp_def,qPochhammerFactor] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hc; simp [Function.comp_def,qPochhammerFactor] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [Function.comp_def,qPochhammerFactor] using hc
  exact hc'.tprod_eq.symm

lemma J_cast (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : |a*b| < 1) :
    (J a b : ℂ)=ramanujanTheta (a:ℂ) (b:ℂ) := by
  have haC : (a:ℂ) ≠ 0 := by exact_mod_cast ha
  have hbC : (b:ℂ) ≠ 0 := by exact_mod_cast hb
  have hn : ‖(a:ℂ)*(b:ℂ)‖ < 1 := by
    rw [← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs]
    exact hab
  rw [ramanujanTheta_eq_thetaProduct _ _ haC hbC hn]
  unfold J ramanujanThetaProduct
  simp only [Complex.ofReal_mul]
  rw [poch_cast _ _ hab,poch_cast _ _ hab,poch_cast _ _ hab]
  push_cast <;> rfl

/-- Five-way partition of the original tprod, including negative first
parameter. The base remains real and |b|<1. -/
def mod5Equiv : (Fin 5 × ℕ) ≃ ℕ where
  toFun p := p.1.val+5*p.2
  invFun n := (⟨n%5,Nat.mod_lt _ (by decide)⟩,n/5)
  left_inv := by
    rintro ⟨r,n⟩
    have hr := r.isLt
    apply Prod.ext
    · apply Fin.ext
      change (r.val+5*n)%5=r.val
      omega
    · change (r.val+5*n)/5=n
      omega
  right_inv n := by change n%5+5*(n/5)=n; omega

private lemma split5_product_of_hasProd {M : Type*}
    [CommMonoid M] [TopologicalSpace M] [ContinuousMul M]
    [RegularSpace M] [T2Space M]
    (F : ℕ → M) (G : Fin 5 → M) (x : M)
    (hF : HasProd F x)
    (hG : ∀ r : Fin 5, HasProd (fun n : ℕ => F (r.val+5*n)) (G r)) :
    x = ∏ r : Fin 5,G r := by
  have hu : HasProd (F ∘ mod5Equiv) x :=
    (mod5Equiv.hasProd_iff (f := F) (a := x)).2 hF
  have hv : HasProd G x := by
    refine HasProd.prod_fiberwise (f := F ∘ mod5Equiv) (g := G) hu ?_
    intro r
    change HasProd (fun n : ℕ => F (r.val+5*n)) (G r)
    exact hG r
  exact HasProd.unique hv (hasProd_fintype G)

private lemma split5_row_hasProd (a b : ℝ) (r : Fin 5) (hb5 : |b^5| < 1) :
    HasProd (fun n : ℕ => 1-a*b^(r.val+5*n)) (qPochR (a*b^r.val) (b^5)) := by
  have hp : HasProd (fun n : ℕ => 1-(a*b^r.val)*(b^5)^n)
      (qPochR (a*b^r.val) (b^5)) :=
    (qPochR_multipliable (a*b^r.val) (b^5) hb5).hasProd
  refine hp.congr_fun ?_
  intro n
  change 1-a*b^(r.val+5*n)=1-(a*b^r.val)*(b^5)^n
  rw [pow_add,pow_mul] <;> ring

set_option maxHeartbeats 2000000 in
lemma split5 (a b : ℝ) (hb : |b| < 1) :
    qPochR a b = ∏ r : Fin 5,qPochR (a*b^r.val) (b^5) := by
  have hb5 : |b^5| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg b) hb (by decide)
  have hF : HasProd (fun n : ℕ => 1-a*b^n) (qPochR a b) :=
    (qPochR_multipliable a b hb).hasProd
  exact split5_product_of_hasProd
    (fun n : ℕ => 1-a*b^n)
    (fun r : Fin 5 => qPochR (a*b^r.val) (b^5))
    (qPochR a b) hF (fun r => split5_row_hasProd a b r hb5)

set_option maxHeartbeats 2000000 in
lemma shift (a b : ℝ) (hb : |b| < 1) :
    qPochR a b=(1-a)*qPochR (a*b) b := by
  let f : ℕ → ℝ := fun n => 1-a*b^n
  have ht : Multipliable (fun n : ℕ => f (n+1)) := by
    refine (qPochR_multipliable (a*b) b hb).congr ?_
    intro n
    dsimp only [f]
    rw [pow_succ] <;> ring
  have he : (∏' n : ℕ,f (n+1))=qPochR (a*b) b := by
    change (∏' n : ℕ,f (n+1))=∏' n : ℕ,(1-(a*b)*b^n)
    refine tprod_congr (fun n => ?_)
    change 1-a*b^(n+1)=1-(a*b)*b^n
    rw [pow_succ] <;> ring
  calc
    qPochR a b = f 0 * (∏' n : ℕ,f (n+1)) :=
      tprod_eq_zero_mul' (f := f) ht
    _ = (1-a)*qPochR (a*b) b := by
      rw [he] <;> simp only [f,pow_zero,mul_one]

lemma J_minus_self (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    J (-q) (-q)=E q^2/E (q^2) := by
  have hq : |q| < 1 := by simpa [abs_of_pos h0] using h1
  have h := qPochR_self_even_odd q hq
  change E q=qPochR q (q^2)*E (q^2) at h
  unfold J
  rw [show (-q)*(-q)=q^2 by ring]
  simp only [neg_neg]
  rw [h]
  field_simp [E_ne q h0 h1 2 (by decide)] <;> ring

lemma J_half_self (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    J (q^2) 1=2*E (q^4)^2/E (q^2) := by
  have hq := pow_abs_lt q h0 h1 2 (by decide)
  have h := qPochR_neg_mul_self (q^2) hq
  rw [show (q^2)^2=q^4 by ring] at h
  change qPochR (-(q^2)) (q^2)*E (q^2)=E (q^4) at h
  have hs := shift (-1) (q^2) hq
  have hs' : qPochR (-1) (q^2)=2*qPochR (-(q^2)) (q^2) := by
    norm_num [neg_one_mul] at hs
    exact hs
  unfold J
  simp only [mul_one]
  rw [hs',← h]
  field_simp [E_ne q h0 h1 2 (by decide)] <;> ring

/-- Four odd factors after removing the multiples of five. -/
lemma odd_product (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    J (-(q^9)) (-q)*J (-(q^3)) (-(q^7)) *
      E (q^2)*E (q^5)=E q*E (q^10)^3 := by
  have hs := split5 q (q^2) (pow_abs_lt q h0 h1 2 (by decide))
  have hs' : qPochR q (q^2) =
      qPochR q (q^10)*qPochR (q^3) (q^10)*
      qPochR (q^5) (q^10)*qPochR (q^7) (q^10)*
      qPochR (q^9) (q^10) := by
    rw [hs]
    simp [Fin.prod_univ_succ,← pow_mul,← pow_succ',
      ← pow_add] <;> ring
  let K := J (-(q^9)) (-q)*J (-(q^3)) (-(q^7))
  have hK : K*qPochR (q^5) (q^10)=E (q^10)^2*qPochR q (q^2) := by
    dsimp [K]
    unfold J
    rw [show -(q^9)*(-q)=q^10 by ring,
      show -(q^3)*(-(q^7))=q^10 by ring,hs']
    simp only [neg_neg]
    ring
  have hX := qPochR_self_even_odd q (by simpa [abs_of_pos h0] using h1)
  have hZ := qPochR_self_even_odd (q^5) (pow_abs_lt q h0 h1 5 (by decide))
  rw [show (q^5)^2=q^10 by ring] at hZ
  change E q=qPochR q (q^2)*E (q^2) at hX
  change E (q^5)=qPochR (q^5) (q^10)*E (q^10) at hZ
  change K*E (q^2)*E (q^5)=E q*E (q^10)^3
  linear_combination E (q^2)*E (q^10)*hK+
    K*E (q^2)*hZ-E (q^10)^3*hX

/-- Four even plus factors after removing the multiples of ten. -/
lemma even_product (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    J (q^4) (q^6)*J (q^8) (q^2)*E (q^2)*E (q^20) =
      E (q^4)*E (q^10)^3 := by
  have hs := split5 (-(q^2)) (q^2) (pow_abs_lt q h0 h1 2 (by decide))
  have hs' : qPochR (-(q^2)) (q^2) =
      qPochR (-(q^2)) (q^10)*qPochR (-(q^4)) (q^10)*
      qPochR (-(q^6)) (q^10)*qPochR (-(q^8)) (q^10)*
      qPochR (-(q^10)) (q^10) := by
    rw [hs]
    simp [Fin.prod_univ_succ,neg_mul,← pow_mul,← pow_add] <;> ring
  let K := J (q^4) (q^6)*J (q^8) (q^2)
  have hK : K*qPochR (-(q^10)) (q^10)=
      E (q^10)^2*qPochR (-(q^2)) (q^2) := by
    dsimp [K]
    unfold J
    rw [show q^4*q^6=q^10 by ring,show q^8*q^2=q^10 by ring,hs']
    ring
  have hU := qPochR_neg_mul_self (q^2) (pow_abs_lt q h0 h1 2 (by decide))
  have hV := qPochR_neg_mul_self (q^10) (pow_abs_lt q h0 h1 10 (by decide))
  rw [show (q^2)^2=q^4 by ring] at hU
  rw [show (q^10)^2=q^20 by ring] at hV
  change qPochR (-(q^2)) (q^2)*E (q^2)=E (q^4) at hU
  change qPochR (-(q^10)) (q^10)*E (q^10)=E (q^20) at hV
  change K*E (q^2)*E (q^20)=E (q^4)*E (q^10)^3
  linear_combination E (q^2)*E (q^10)*hK-
    K*E (q^2)*hV+E (q^10)^3*hU

/-! At the real nome, transport the actual lattice sums through JTP.
This helper isolates the cast and finite natural exponent arithmetic. -/

local notation "S" => _root_.RNotes.PartI.Chapter02.Euler251Lattice.S

lemma S_cast_J (q σ : ℝ) (h0 : 0 < q) (h1 : q < 1)
    (hσ : σ=1 ∨ σ=-1) (N L : ℤ) (i j : ℕ)
    (hij : (i:ℤ)+(j:ℤ)=2*N) (hd : (i:ℤ)-(j:ℤ)=2*L)
    (hij0 : i+j ≠ 0) :
    S (q:ℂ) (σ:ℂ) N L=(J (σ*q^i) (σ*q^j):ℂ) := by
  have hz : (q:ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hσC : (σ:ℂ)=1 ∨ (σ:ℂ)=-1 := by
    rcases hσ with h|h <;> subst σ <;> norm_num
  have hs0 : σ ≠ 0 := by rcases hσ with h|h <;> rw [h] <;> norm_num
  have hs2 : σ^2=1 := by rcases hσ with h|h <;> rw [h] <;> norm_num
  have hm : (σ*q^i)*(σ*q^j)=q^(i+j) := by
    calc
      _ = σ^2*(q^i*q^j) := by ring
      _ = _ := by rw [hs2,one_mul,← pow_add]
  have hab : |(σ*q^i)*(σ*q^j)| < 1 := by
    rw [hm]
    exact pow_abs_lt q h0 h1 _ hij0
  have hj := J_cast (σ*q^i) (σ*q^j)
    (mul_ne_zero hs0 (pow_ne_zero i h0.ne'))
    (mul_ne_zero hs0 (pow_ne_zero j h0.ne')) hab
  rw [S_eq_theta (q:ℂ) (σ:ℂ) hz hσC N L i j hij hd]
  simpa only [Complex.ofReal_mul,Complex.ofReal_pow] using hj.symm

theorem raw_minus (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    J (-q) (-q)^2-J (-(q^5)) (-(q^5))^2 =
      -4*q*(J (-(q^9)) (-q)*J (-(q^3)) (-(q^7))) := by
  have hz : (q:ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hn : ‖(q:ℂ)‖ < 1 := by
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos h0] using h1
  have h := minus_lanes (q:ℂ) hz hn
  have cast (N L : ℤ) (i j : ℕ)
      (hs : (i:ℤ)+(j:ℤ)=2*N) (hd : (i:ℤ)-(j:ℤ)=2*L)
      (hp : i+j ≠ 0) :
      S (q:ℂ) (-1) N L=(J (-(q^i)) (-(q^j)):ℂ) := by
    simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul] using
      S_cast_J q (-1) h0 h1 (Or.inr rfl) N L i j hs hd hp
  rw [cast 1 0 1 1 (by norm_num) (by norm_num) (by decide),
    cast 5 0 5 5 (by norm_num) (by norm_num) (by decide),
    cast 5 4 9 1 (by norm_num) (by norm_num) (by decide),
    cast 5 (-2) 3 7 (by norm_num) (by norm_num) (by decide)] at h
  simp only [pow_one] at h
  exact_mod_cast h

theorem raw_half (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    J (q^2) 1^2-q^2*J (q^10) 1^2 =
      4*(J (q^4) (q^6)*J (q^8) (q^2)) := by
  have hz : (q:ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hn : ‖(q:ℂ)‖ < 1 := by
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos h0] using h1
  have h := half_lanes (q:ℂ) hz hn
  have cast (N L : ℤ) (i j : ℕ)
      (hs : (i:ℤ)+(j:ℤ)=2*N) (hd : (i:ℤ)-(j:ℤ)=2*L)
      (hp : i+j ≠ 0) :
      S (q:ℂ) 1 N L=(J (q^i) (q^j):ℂ) := by
    simpa only [Complex.ofReal_one,one_mul] using
      S_cast_J q 1 h0 h1 (Or.inl rfl) N L i j hs hd hp
  rw [cast 1 1 2 0 (by norm_num) (by norm_num) (by decide),
    cast 5 5 10 0 (by norm_num) (by norm_num) (by decide),
    cast 5 (-1) 4 6 (by norm_num) (by norm_num) (by decide),
    cast 5 3 8 2 (by norm_num) (by norm_num) (by decide)] at h
  simp only [pow_zero] at h
  exact_mod_cast h

theorem euler_A (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    E (q^5)*(E q^4*E (q^10)^2-E (q^2)^2*E (q^5)^4) =
      -4*q*E q*E (q^2)*E (q^10)^5 := by
  have h := raw_minus q h0 h1
  have h5 := J_minus_self (q^5) (pow_pos h0 _)
    (pow_lt_one₀ h0.le h1 (by decide))
  rw [show (q^5)^2=q^10 by ring] at h5
  rw [J_minus_self q h0 h1,h5] at h
  have hP := odd_product q h0 h1
  let X := E q
  let Y := E (q^2)
  let Z := E (q^5)
  let W := E (q^10)
  let K := J (-(q^9)) (-q)*J (-(q^3)) (-(q^7))
  have hY : Y ≠ 0 := E_ne q h0 h1 2 (by decide)
  have hW : W ≠ 0 := E_ne q h0 h1 10 (by decide)
  change (X^2/Y)^2-(Z^2/W)^2 = -4*q*K at h
  change K*Y*Z=X*W^3 at hP
  have hh : X^4*W^2-Y^2*Z^4=-4*q*K*Y^2*W^2 := by
    field_simp [hY,hW] at h
    linear_combination h
  change Z*(X^4*W^2-Y^2*Z^4)=-4*q*X*Y*W^5
  linear_combination Z*hh-4*q*Y*W^2*hP

theorem euler_B (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    E (q^20)*(E (q^4)^4*E (q^10)^2-
      q^2*E (q^20)^4*E (q^2)^2)=E (q^4)*E (q^2)*E (q^10)^5 := by
  have h := raw_half q h0 h1
  have h5 := J_half_self (q^5) (pow_pos h0 _)
    (pow_lt_one₀ h0.le h1 (by decide))
  rw [show (q^5)^2=q^10 by ring,show (q^5)^4=q^20 by ring] at h5
  rw [J_half_self q h0 h1,h5] at h
  have hP := even_product q h0 h1
  let U := E (q^4)
  let V := E (q^20)
  let Y := E (q^2)
  let W := E (q^10)
  let K := J (q^4) (q^6)*J (q^8) (q^2)
  have hY : Y ≠ 0 := E_ne q h0 h1 2 (by decide)
  have hW : W ≠ 0 := E_ne q h0 h1 10 (by decide)
  change (2*U^2/Y)^2-q^2*(2*V^2/W)^2=4*K at h
  change K*Y*V=U*W^3 at hP
  have hh : U^4*W^2-q^2*V^4*Y^2=K*Y^2*W^2 := by
    field_simp [hY,hW] at h
    linear_combination h/4
  change V*(U^4*W^2-q^2*V^4*Y^2)=U*Y*W^5
  linear_combination V*hh+Y*W^2*hP

end RNotes.PartI.Chapter02.Euler251Products


