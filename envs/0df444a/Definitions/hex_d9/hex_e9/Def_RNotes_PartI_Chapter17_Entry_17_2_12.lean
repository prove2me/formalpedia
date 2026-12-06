-- Prove2me | Definitions.hex_d9.hex_e9.Def_RNotes_PartI_Chapter17_Entry_17_2_12
-- name    : RNotes_PartI_Chapter17_Entry_17_2_12
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T20:23:05.002991+00:00
-- url     : https://prove2.me/theorems/d9e97256-bc44-5b5f-9b40-4566556c31fe
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_2_12
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_2_12` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 8 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_2_12 of the rnote repository at 10f18208.

import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_3d.hex_31.Def_RNotes_PartI_Chapter17_Entry_17_2_12_Series
import Definitions.hex_cb.hex_ff.Def_RNotes_PartI_Chapter02_QPochRLemmas

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 17.2.12

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 17.2.12.
The statement is the proposition `RNotes.PartI.Chapter17.e17212` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter17.Entry_17_2_12

open RNotes RNotes.PartI.Chapter17
open UpperHalfPlane
open RNotes.PartI.Chapter02.ModularM57
open scoped BigOperators

private theorem eta_ne {z : ℂ} (hz : 0 < z.im) :
    ModularForm.eta z ≠ 0 := ModularForm.eta_ne_zero hz

private theorem qPoch_ofReal {x : ℝ} (hx : |x|<1) :
    qPochhammerInfinity (x : ℂ) (x : ℂ) =
      (RNotes.PartI.Chapter02.qPochR x x : ℂ) := by
  have h := (RNotes.PartI.Chapter02.qPochR_multipliable x x hx).map_tprod
    Complex.ofRealHom Complex.continuous_ofReal
  calc
    _ = ∏' n : ℕ, Complex.ofRealHom (1-x*x^n) := by
      unfold qPochhammerInfinity
      apply tprod_congr
      intro n
      simp only [qPochhammerFactor,Complex.ofRealHom_eq_coe,
        Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_pow]
    _ = _ := h.symm

private theorem f_cast {x : ℝ} (hx : |x|<1) :
    (f x : ℂ) = RNotes.PartIII.Chapter06.EtaProductPhase.eulerProduct (x : ℂ) := by
  have h := qPoch_ofReal hx
  have hf : f x = RNotes.PartI.Chapter02.qPochR x x := by
    unfold f
    rw [h,Complex.ofReal_re]
  rw [hf,← h]
  unfold qPochhammerInfinity RNotes.PartIII.Chapter06.EtaProductPhase.eulerProduct
  apply tprod_congr
  intro n
  simp [qPochhammerFactor,pow_succ,mul_comm]

private noncomputable def tau (q : ℝ) (h0 : 0<q) (h1 : q<1) : ℍ :=
  ⟨((-Real.log q/(2*Real.pi) : ℝ) : ℂ)*Complex.I,
    by
      have hp : 0 < -Real.log q/(2*Real.pi) :=
        div_pos (neg_pos.mpr (Real.log_neg h0 h1)) (by positivity)
      simpa only [Complex.mul_I_im,Complex.ofReal_re] using hp⟩

private theorem eta_real (q : ℝ) (h0 : 0<q) (h1 : q<1)
    (d : ℕ) (hd : 0<d) :
    ModularForm.eta ((d : ℂ)*(tau q h0 h1 : ℂ)) =
      ((Real.rpow q ((d : ℝ)/24)*f (q^d) : ℝ) : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  let t : ℝ := -Real.log q/(2*Real.pi)
  have hq : RNotes.PartIII.Chapter06.EtaProductPhase.q
      ((d : ℂ)*(tau q h0 h1 : ℂ)) = ((q^d : ℝ) : ℂ) := by
    unfold RNotes.PartIII.Chapter06.EtaProductPhase.q
    change Complex.exp (2*(Real.pi : ℂ)*Complex.I*((d : ℂ)*((t : ℂ)*Complex.I)))=_
    have he : 2*(Real.pi : ℂ)*Complex.I*((d : ℂ)*((t : ℂ)*Complex.I)) =
        (d : ℂ)*(Real.log q : ℂ) := by
      calc
        _ = 2*(Real.pi : ℂ)*(d : ℂ)*(t : ℂ)*(Complex.I*Complex.I) := by ring
        _ = _ := by
          rw [Complex.I_mul_I]
          dsimp [t]
          push_cast
          field_simp [hpi] <;> ring
    rw [he,Complex.exp_nat_mul,← Complex.ofReal_exp,Real.exp_log h0,Complex.ofReal_pow]
  have hpref : Complex.exp ((Real.pi : ℂ)*Complex.I*((d : ℂ)*(tau q h0 h1 : ℂ))/12) =
      (Real.rpow q ((d : ℝ)/24) : ℂ) := by
    simp only [Real.rpow_eq_pow]
    rw [Real.rpow_def_of_pos h0,Complex.ofReal_exp]
    congr 1
    change (Real.pi : ℂ)*Complex.I*((d : ℂ)*((t : ℂ)*Complex.I))/12=_
    calc
      _ = (Real.pi : ℂ)*(d : ℂ)*(t : ℂ)*(Complex.I*Complex.I)/12 := by ring
      _ = _ := by
        rw [Complex.I_mul_I]
        dsimp [t]
        push_cast
        field_simp [hpi] <;> ring
  have hqd : |q^d|<1 := by
    rw [abs_pow,abs_of_pos h0]
    exact pow_lt_one₀ h0.le h1 (by omega)
  rw [RNotes.PartIII.Chapter06.EtaSTTransform.eta_eq_etaProduct,
    RNotes.PartIII.Chapter06.EtaProductPhase.etaProduct,hq,hpref,
    ← f_cast hqd,Complex.ofReal_mul]

private theorem poly_to_equation (a b c d : ℂ)
    (ha : a≠0) (hb : b≠0) (hc : c≠0) (hd : d≠0)
    (hp : a^5*b^5*c*d-5*a^3*b^3*c^3*d^3+49*a*b*c^5*d^5-
      b^6*c^6+5*a*b^5*c^5*d+5*a^5*b*c*d^5+a^6*d^6=0) :
    ((a/c)*(b/d))^2+(7/((a/c)*(b/d)))^2-5 =
      ((b/d)/(a/c))^3-((a/c)/(b/d))^3-
        5*(((b/d)/(a/c))^2+((a/c)/(b/d))^2) := by
  let L : ℂ := ((a/c)*(b/d))^2+(7/((a/c)*(b/d)))^2-5
  let R : ℂ := ((b/d)/(a/c))^3-((a/c)/(b/d))^3-
        5*(((b/d)/(a/c))^2+((a/c)/(b/d))^2)
  have he : (L-R)*(a*b*c*d)^3=0 := by
    calc
      _ = a^5*b^5*c*d-5*a^3*b^3*c^3*d^3+49*a*b*c^5*d^5-
        b^6*c^6+5*a*b^5*c^5*d+5*a^5*b*c*d^5+a^6*d^6 := by
        dsimp [L,R]
        field_simp [ha,hb,hc,hd] <;> ring
      _ = 0 := hp
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right
    (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd)))

private theorem eta_poly (τ : ℍ) :
    let a := ModularForm.eta (τ : ℂ)
    let b := ModularForm.eta (5*(τ : ℂ))
    let c := ModularForm.eta (7*(τ : ℂ))
    let d := ModularForm.eta (35*(τ : ℂ))
    a^5*b^5*c*d-5*a^3*b^3*c^3*d^3+49*a*b*c^5*d^5-
      b^6*c^6+5*a*b^5*c^5*d+5*a^5*b*c*d^5+a^6*d^6=0 := by
  have h := RNotes.PartI.Chapter17.M57Squared.etaM57_zero τ
  norm_num [etaM57,etaMonomial,row,r1,r5,r7,r35,Fin.sum_univ_succ] at h
  dsimp only
  linear_combination h

/-- Entry 17.2.12: `e17212` holds for all parameters. -/
theorem entry_17_2_12 (q : ℝ) : RNotes.PartI.Chapter17.e17212 q := by
  intro hq
  rcases hq with ⟨h0,h1⟩
  let τ := tau q h0 h1
  let a := ModularForm.eta (τ : ℂ)
  let b := ModularForm.eta (5*(τ : ℂ))
  let c := ModularForm.eta (7*(τ : ℂ))
  let d := ModularForm.eta (35*(τ : ℂ))
  have ha : a≠0 := eta_ne τ.im_pos
  have hb : b≠0 := eta_ne (by
    change 0 < ((5 : ℂ)*(τ : ℂ)).im
    simpa [Complex.mul_im] using (show 0 < 5*τ.im by positivity))
  have hc : c≠0 := eta_ne (by
    change 0 < ((7 : ℂ)*(τ : ℂ)).im
    simpa [Complex.mul_im] using (show 0 < 7*τ.im by positivity))
  have hd : d≠0 := eta_ne (by
    change 0 < ((35 : ℂ)*(τ : ℂ)).im
    simpa [Complex.mul_im] using (show 0 < 35*τ.im by positivity))
  have ha' : a = (Real.rpow q (1/24)*f q : ℝ) := by
    simpa only [a,τ,Nat.cast_one,one_mul,pow_one] using eta_real q h0 h1 1 (by decide)
  have hb' : b = (Real.rpow q (5/24)*f (q^5) : ℝ) := by
    simpa only [b,τ,Nat.cast_ofNat] using eta_real q h0 h1 5 (by decide)
  have hc' : c = (Real.rpow q (7/24)*f (q^7) : ℝ) := by
    simpa only [c,τ,Nat.cast_ofNat] using eta_real q h0 h1 7 (by decide)
  have hd' : d = (Real.rpow q (35/24)*f (q^35) : ℝ) := by
    simpa only [d,τ,Nat.cast_ofNat] using eta_real q h0 h1 35 (by decide)
  have hf7 : f (q^7) ≠ 0 := by
    intro h
    apply hc
    simp [hc',h]
  have hf35 : f (q^35) ≠ 0 := by
    intro h
    apply hd
    simp [hd',h]
  have hpow1 : Real.rpow q (1/24)*Real.rpow q (1/4)=Real.rpow q (7/24) := by
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_add h0]
    congr 1 <;> norm_num
  have hpow2 : Real.rpow q (5/24)*Real.rpow q (5/4)=Real.rpow q (35/24) := by
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_add h0]
    congr 1 <;> norm_num
  have hu : (set3u q 7 : ℂ)=a/c := by
    rw [ha',hc']
    norm_num [set3u,rp]
    push_cast
    have h1c : (Real.rpow q (1/24) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos h0 _).ne'
    have h7c : (Real.rpow q (7/24) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos h0 _).ne'
    have hqc : (Real.rpow q (1/4) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos h0 _).ne'
    have hf : (f (q^7) : ℂ) ≠ 0 := by exact_mod_cast hf7
    have he : (Real.rpow q (1/24) : ℂ)*(Real.rpow q (1/4) : ℂ) =
        (Real.rpow q (7/24) : ℂ) := by exact_mod_cast hpow1
    simp only [Real.rpow_eq_pow] at he h1c h7c hqc
    rw [← he]
    field_simp [h1c,h7c,hqc,hf] <;> ring
  have hv : (set3v q 7 : ℂ)=b/d := by
    rw [hb',hd']
    norm_num [set3v,rp]
    push_cast
    have h5c : (Real.rpow q (5/24) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos h0 _).ne'
    have h35c : (Real.rpow q (35/24) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos h0 _).ne'
    have hqc : (Real.rpow q (5/4) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos h0 _).ne'
    have hf : (f (q^35) : ℂ) ≠ 0 := by exact_mod_cast hf35
    have he : (Real.rpow q (5/24) : ℂ)*(Real.rpow q (5/4) : ℂ) =
        (Real.rpow q (35/24) : ℂ) := by exact_mod_cast hpow2
    simp only [Real.rpow_eq_pow] at he h5c h35c hqc
    rw [← he]
    field_simp [h5c,h35c,hqc,hf] <;> ring
  have he := poly_to_equation a b c d ha hb hc hd (eta_poly τ)
  rw [← hu,← hv] at he
  change (set3u q 7*set3v q 7)^2+(7/(set3u q 7*set3v q 7))^2-5 =
    (set3v q 7/set3u q 7)^3-(set3u q 7/set3v q 7)^3-
      5*((set3v q 7/set3u q 7)^2+(set3u q 7/set3v q 7)^2)
  exact_mod_cast he

end RNotes.PartI.Chapter17.Entry_17_2_12


