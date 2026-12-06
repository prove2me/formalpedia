-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_15_4_1_c
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:00:55.421081+00:00
-- url     : https://prove2.me/submissions/32a49fc0-b76b-4be3-8f0a-9b702c63ba08

import Definitions.hex_54.hex_5d.Def_RamanujanLostNotebook_PartI_ch15_ch15Elliptic
import Definitions.hex_55.hex_d3.Def_RamanujanLostNotebook_PartI_ch15_ch15Epsilon
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_eb.hex_22.Def_RamanujanLostNotebook_PartI_ch15_ch15Psi
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Definitions.hex_1f.hex_19.Def_RNotes_PartI_Chapter15_Entry_15_6_3
import Definitions.hex_c7.hex_dd.Def_RNotes_PartI_Chapter15_Entry_15_6_1
import Definitions.hex_81.hex_94.Def_RNotes_PartII_Chapter04_Entry_4_2_7
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_15_4_1_c`

Title: Order-five elliptic representation c.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Entry 15.4.1, p. 333, eq. (15.4.3).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
open MeasureTheory
namespace RamanujanLostNotebook.PartI

namespace E1541C

open RNotes RNotes.PartI.Chapter15
open Filter Set MeasureTheory intervalIntegral
open scoped Topology BigOperators Interval
open RNotes.PartI.Chapter01.Entry_1_3_1_Products (U residueProduct reciprocal_identity U_ne_zero)
open RNotes.PartI.Chapter03.RRThetaBridge (rrUnitR rrUnitC rrUnitR_cast rrUnitR_pos qPochR_cast F_eq_rrUnitC)
open RNotes.PartI.Chapter02 (qPochR qPochR_pos)
open RNotes.PartI.Chapter02.ProductDerivative

noncomputable section

-- The following elementary product and derivative bridges are copied from
-- the already established Chapter 15 entries 15.6.3 and 15.6.1.
private theorem disk {q : ℝ} (hq : domain q) : ‖(q : ℂ)‖ < 1 := by
  simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq.1] using hq.2

private theorem domPow {q : ℝ} (hq : domain q) : domain (q^5) :=
  ⟨pow_pos hq.1 _, pow_lt_one₀ hq.1.le hq.2 (by decide)⟩

private theorem f_cast {q : ℝ} (hq : domain q) :
    (f q : ℂ) = qPochhammerInfinity (q:ℂ) (q:ℂ) := by
  have he := qPochR_cast q q (by simpa [abs_of_pos hq.1] using hq.2)
  change (RNotes.PartI.Chapter02.qPochR q q : ℂ) =
    qPochhammerInfinity (q:ℂ) (q:ℂ) at he
  unfold f
  rw [← he]
  simp

private theorem f_pos {q : ℝ} (hq : domain q) : 0 < f q := by
  have ha : |q| < 1 := by simpa [abs_of_pos hq.1] using hq.2
  have he := congrArg Complex.re (qPochR_cast q q ha)
  have he' : RNotes.PartI.Chapter02.qPochR q q = f q := by
    simpa [f] using he
  rw [← he']
  exact RNotes.PartI.Chapter02.qPochR_pos q q ha ha

private theorem U_eq (z : ℂ) : U z = rrUnitC z := by
  simp [U, residueProduct, rrUnitC]

private theorem U_cast {q : ℝ} (hq : domain q) :
    (rrUnitR q : ℂ) = U (q:ℂ) := by
  rw [U_eq]
  exact rrUnitR_cast q (by simpa [abs_of_pos hq.1] using hq.2)

private theorem u_as (q : ℝ) : u q = q^((1:ℝ)/5) * (U (q:ℂ)).re := by
  simp only [u, U, residueProduct, pow_one] <;> rfl

private theorem u_pos {q : ℝ} (hq : domain q) : 0 < u q := by
  rw [u_as, ← U_cast hq, Complex.ofReal_re]
  exact mul_pos (Real.rpow_pos_of_pos hq.1 _)
    (rrUnitR_pos q (by simpa [abs_of_pos hq.1] using hq.2))

private def K (q : ℝ) : ℝ := f q^5/(q*f (q^5))
private def dU (q : ℝ) : ℝ := u q*K q/5

private theorem U_real_deriv {q : ℝ} (hq : domain q) :
    HasDerivAt (fun t : ℝ => (U (t:ℂ)).re)
      ((rrUnitR q)*(f q^5/f (q^5)-1)/(5*q)) q := by
  let C := RNotes.PartI.Chapter03.C
  have hC (z : ℂ) (hz : ‖z‖ < 1) : C z = 1/U z := by
    change 1/RNotes.PartI.Chapter03.F z = _
    rw [F_eq_rrUnitC z hz, ← U_eq z]
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.1.ne'
  have hU := U_ne_zero (q:ℂ) (disk hq)
  obtain ⟨c,hd,he⟩ := RNotes.PartI.Chapter03.Entry_3_2_4.entry_3_2_4 (q:ℂ) (disk hq)
  change HasDerivAt C c (q:ℂ) at hd
  change 5*(q:ℂ)*c = (1-qPochhammerInfinity (q:ℂ) (q:ℂ)^5 /
    qPochhammerInfinity ((q:ℂ)^5) ((q:ℂ)^5))*C (q:ℂ) at he
  have hc0 : C (q:ℂ) ≠ 0 := by rw [hC _ (disk hq)]; exact div_ne_zero one_ne_zero hU
  have hnear : ∀ᶠ z : ℂ in 𝓝 (q:ℂ), ‖z‖ < 1 :=
    (continuousAt_id.norm.tendsto.eventually (isOpen_Iio.mem_nhds (disk hq)))
  have heq : U =ᶠ[𝓝 (q:ℂ)] (fun z => (C z)⁻¹) := by
    filter_upwards [hnear] with z hz
    rw [hC z hz]
    simp
  have hder : HasDerivAt U (-c/(C (q:ℂ))^2) (q:ℂ) := by
    exact (hd.inv hc0).congr_of_eventuallyEq heq
  have hc : c = (1-qPochhammerInfinity (q:ℂ) (q:ℂ)^5 /
        qPochhammerInfinity ((q:ℂ)^5) ((q:ℂ)^5))*C (q:ℂ)/(5*(q:ℂ)) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num : (5:ℂ) ≠ 0) hqC)).2
    linear_combination he
  have hval : -c/(C (q:ℂ))^2 =
      ((rrUnitR q*(f q^5/f (q^5)-1)/(5*q) : ℝ):ℂ) := by
    rw [hc, hC _ (disk hq), ← Complex.ofReal_pow, ← f_cast hq,
      ← f_cast (domPow hq), ← U_cast hq]
    push_cast
    have hU' : (rrUnitR q:ℂ) ≠ 0 := by rwa [U_cast hq]
    field_simp [hqC, hU', show (f (q^5):ℂ) ≠ 0 by exact_mod_cast (f_pos (domPow hq)).ne'] <;> ring
  rw [hval] at hder
  simpa only [Complex.ofReal_re] using hder.real_of_complex

private theorem u_deriv {q : ℝ} (hq : domain q) : HasDerivAt u (dU q) q := by
  have hr : HasDerivAt (fun t : ℝ => t^((1:ℝ)/5))
      ((1/5)*q^((1:ℝ)/5-1)) q :=
    Real.hasDerivAt_rpow_const (Or.inl hq.1.ne')
  have hd := hr.mul (U_real_deriv hq)
  have hf : u = ((fun t : ℝ => t^((1:ℝ)/5)) *
      (fun t : ℝ => (U (t:ℂ)).re)) := by
    funext t
    exact u_as t
  rw [← hf] at hd
  have hval : (1/5)*q^((1:ℝ)/5-1)*(U (q:ℂ)).re +
      q^((1:ℝ)/5)*(rrUnitR q*(f q^5/f (q^5)-1)/(5*q)) = dU q := by
    rw [Real.rpow_sub hq.1, Real.rpow_one, ← U_cast hq, Complex.ofReal_re]
    unfold dU K
    rw [u_as, ← U_cast hq, Complex.ofReal_re]
    field_simp [hq.1.ne', (f_pos (domPow hq)).ne'] <;> ring
  rw [hval] at hd
  exact hd

private theorem abs_disk (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    |t| < 1 := by rwa [abs_of_nonneg h0]

private theorem complex_disk (t : ℝ) (h : |t| < 1) :
    ‖(t : ℂ)‖ < 1 := by
  simpa only [Complex.norm_real,Real.norm_eq_abs] using h

private theorem f_eq_real (t : ℝ) (h : |t| < 1) :
    f t = qPochR t t := by
  have hc := RNotes.PartI.Chapter02.T1RRAnalytic.poch_cast t t h
  unfold f
  rw [← hc,Complex.ofReal_re]

private theorem u_eq_old (t : ℝ) (ht : domain t) :
    u t = RNotes.PartI.Chapter02.R t := by
  rw [u_as, ← U_cast ht, Complex.ofReal_re]
  exact (RNotes.PartI.Chapter03.RRThetaBridge.R_eq_rrUnit t ht.1 ht.2).symm

private theorem f_pos_any (t : ℝ) (h : |t| < 1) : 0 < f t := by
  rw [f_eq_real t h]
  exact qPochR_pos t t h h

private theorem f_cast_any (t : ℝ) (h : |t| < 1) :
    (f t : ℂ) = qPochhammerInfinity (t:ℂ) (t:ℂ) := by
  rw [f_eq_real t h]
  exact RNotes.PartI.Chapter02.T1RRAnalytic.poch_cast t t h

private theorem f_cont (t : ℝ) (h : |t| < 1) : ContinuousAt f t :=
  (hasDerivAt_fm (complex_disk t h)).real_of_complex.continuousAt

private theorem domain_pow {t : ℝ} (h : domain t) (n : ℕ) (hn : n ≠ 0) :
    domain (t^n) :=
  ⟨pow_pos h.1 _, pow_lt_one₀ h.1.le h.2 hn⟩

private theorem abs_pow_disk {t : ℝ} (h : |t| < 1) (n : ℕ) (hn : n ≠ 0) :
    |t^n| < 1 := by
  rw [abs_pow]
  exact pow_lt_one₀ (abs_nonneg _) h hn

private theorem psi_bridge (z : ℂ) :
    thetaPsi z = RNotes.PartII.Chapter01.Entry_1_6_6.psi z := by
  unfold thetaPsi RNotes.PartII.Chapter01.Entry_1_6_6.psi
    RNotes.PartII.Chapter01.Entry_1_6_6.psiTerm
  apply tsum_congr
  intro n
  have ht := RNotesQseries.two_mul_triangular n
  have he : n*(n+1)/2 = RNotesQseries.triangular n := by omega
  rw [he]

private theorem psi_product (t : ℝ) (h : |t| < 1) :
    ch15Psi t = f (t^2)^2/f t := by
  have h2 := abs_pow_disk h 2 (by decide)
  have hn := complex_disk t h
  have hprod := RNotes.qPochhammerInfinity_even_odd (t:ℂ) (t:ℂ) hn
  rw [← pow_two] at hprod
  have hcast := f_cast_any t h
  have hcast2 : (f (t^2):ℂ) =
      qPochhammerInfinity ((t:ℂ)^2) ((t:ℂ)^2) := by
    rw [← Complex.ofReal_pow t 2]
    exact f_cast_any (t^2) h2
  have hp := RNotes.PartII.Chapter04.Entry_4_2_7.specializedProductQuotient_eq_psi
    (t:ℂ) hn
  have ho := RNotes.PartII.Chapter04.Entry_4_2_7.oddProduct_ne_zero (t:ℂ) hn
  have hf2 : (f (t^2):ℂ) ≠ 0 := by exact_mod_cast (f_pos_any (t^2) h2).ne'
  have he : thetaPsi (t:ℂ) = ((f (t^2)^2/f t : ℝ):ℂ) := by
    rw [psi_bridge, ← hp, Complex.ofReal_div, Complex.ofReal_pow, hcast, hprod, ← hcast2]
    field_simp [ho,hf2] <;> ring
  unfold ch15Psi
  rw [he, Complex.ofReal_re]

private theorem psi_pos (t : ℝ) (h : |t| < 1) : 0 < ch15Psi t := by
  rw [psi_product t h]
  exact div_pos (pow_pos (f_pos_any _ (abs_pow_disk h 2 (by decide))) 2)
    (f_pos_any _ h)

private theorem psi_cont (t : ℝ) (h : |t| < 1) : ContinuousAt ch15Psi t := by
  have hc : ContinuousAt (fun x : ℝ => x^2) t := by fun_prop
  have hf : ContinuousAt (fun x : ℝ => f (x^2)) t :=
    ContinuousAt.comp' (f := fun x : ℝ => x^2) (x := t)
      (f_cont _ (abs_pow_disk h 2 (by decide))) hc
  have hh := (hf.pow 2).div (f_cont t h) (f_pos_any t h).ne'
  apply hh.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds h] with x hx
  exact psi_product x hx

private def w (t : ℝ) : ℝ := u t*u (t^2)^2
private def L (x : ℝ) : ℝ := 1+x-x^2
private def P (x : ℝ) : ℝ := 1-4*x-x^2
private def D (t : ℝ) : ℝ := f t^6/(t*f (t^5)^6)
private def v (t : ℝ) : ℝ := t*(ch15Psi (t^5)/ch15Psi t)^2

private theorem D_pos (t : ℝ) (ht : domain t) : 0 < D t := by
  unfold D
  exact div_pos (pow_pos (f_pos ht) _)
    (mul_pos ht.1 (pow_pos (f_pos (domPow ht)) _))

private theorem v_pos (t : ℝ) (ht : domain t) : 0 < v t := by
  unfold v
  exact mul_pos ht.1 (pow_pos (div_pos
    (psi_pos _ (abs_disk _ (domPow ht).1.le (domPow ht).2))
    (psi_pos _ (abs_disk _ ht.1.le ht.2))) 2)

private theorem w_core (t : ℝ) (ht : domain t) :
    0 < w t ∧ w t < 1 ∧
      u (t^2)*(1-w t) = u t^2*(1+w t) := by
  have ht2 := domain_pow ht 2 (by decide)
  have hx := u_pos ht
  have hy := u_pos ht2
  have hsum : 0 < u (t^2)+u t^2 := add_pos hy (pow_pos hx 2)
  have hh := RNotes.PartI.Chapter03.Entry_3_2_10.entry_3_2_10_a t ht.1 ht.2
  rw [← u_eq_old t ht, ← u_eq_old (t^2) ht2] at hh
  change (u (t^2)-u t^2)/(u (t^2)+u t^2) = w t at hh
  refine ⟨mul_pos hx (pow_pos hy 2), ?_, ?_⟩
  · rw [← hh]
    exact (div_lt_iff₀ hsum).2 (by nlinarith only [pow_pos hx 2])
  · have he := (div_eq_iff hsum.ne').mp hh
    linear_combination he

private theorem L_pos (t : ℝ) (ht : domain t) : 0 < L (w t) := by
  obtain ⟨hw,hw1,_⟩ := w_core t ht
  unfold L
  nlinarith only [mul_pos hw (sub_pos.mpr hw1)]

private theorem w_powers (t : ℝ) (ht : domain t) :
    u t^5 = w t*(1-w t)^2/(1+w t)^2 ∧
      u (t^2)^5 = w t^2*(1+w t)/(1-w t) := by
  obtain ⟨hw,hw1,hr⟩ := w_core t ht
  have hp : 0 < 1+w t := by positivity
  have hm := sub_pos.mpr hw1
  constructor
  · apply (eq_div_iff (pow_ne_zero 2 hp.ne')).2
    calc
      _ = u t*(u t^2*(1+w t))^2 := by ring
      _ = u t*(u (t^2)*(1-w t))^2 := by rw [hr]
      _ = w t*(1-w t)^2 := by unfold w; ring
  · apply (eq_div_iff hm.ne').2
    calc
      _ = u (t^2)^4*(u (t^2)*(1-w t)) := by ring
      _ = u (t^2)^4*(u t^2*(1+w t)) := by rw [hr]
      _ = w t^2*(1+w t) := by unfold w; ring

private theorem D_eq (t : ℝ) (ht : domain t) :
    D t = 1/u t^5-u t^5-11 := by
  have hh := RNotes.PartI.Chapter02.T1RRAnalytic.rr_fifth_real t ht.1 ht.2
  rw [← u_eq_old t ht] at hh
  change 1/u t^5-u t^5-11 =
    qPochR t t^6/(t*qPochR (t^5) (t^5)^6) at hh
  rw [← f_eq_real t (abs_disk t ht.1.le ht.2),
    ← f_eq_real (t^5) (abs_disk _ (domPow ht).1.le (domPow ht).2)] at hh
  exact hh.symm

private theorem w_defects (t : ℝ) (ht : domain t) :
    D t = P (w t)^2*L (w t)/(w t*(1-w t^2)^2) ∧
      D (t^2) = P (w t)*L (w t)^2/(w t^2*(1-w t^2)) := by
  obtain ⟨hw,hw1,_⟩ := w_core t ht
  obtain ⟨hx,hy⟩ := w_powers t ht
  have hm := sub_pos.mpr hw1
  have hp : 0 < 1+w t := by positivity
  have hs : 0 < 1-w t^2 := sub_pos.mpr (pow_lt_one₀ hw.le hw1 (by decide))
  constructor
  · rw [D_eq t ht,hx]
    unfold P L
    field_simp [hw.ne',hm.ne',hp.ne',hs.ne'] <;> ring
  · rw [D_eq (t^2) (domain_pow ht 2 (by decide)),hy]
    unfold P L
    field_simp [hw.ne',hm.ne',hp.ne',hs.ne'] <;> ring

private theorem P_pos (t : ℝ) (ht : domain t) : 0 < P (w t) := by
  obtain ⟨hw,hw1,_⟩ := w_core t ht
  have hD := D_pos (t^2) (domain_pow ht 2 (by decide))
  rw [(w_defects t ht).2] at hD
  have hs := sub_pos.mpr (pow_lt_one₀ hw.le hw1 (by decide : (2:ℕ) ≠ 0))
  by_contra! hn
  have hneg := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg (L (w t))))
    (mul_nonneg (sq_nonneg (w t)) hs.le)
  exact (not_lt_of_ge hneg) hD

private theorem v_cube (t : ℝ) (ht : domain t) :
    v t^3 * D (t^2)^2 = D t := by
  have h2 := domain_pow ht 2 (by decide)
  have h5 := domPow ht
  have h10 := domain_pow ht 10 (by decide)
  have ha := f_pos ht
  have hb := f_pos h2
  have hc := f_pos h5
  have hd := f_pos h10
  unfold v D
  rw [psi_product t (abs_disk t ht.1.le ht.2),
    psi_product (t^5) (abs_disk _ h5.1.le h5.2),
    show (t^5)^2=t^10 by ring, show (t^2)^5=t^10 by ring]
  field_simp [ht.1.ne',ha.ne',hb.ne',hc.ne',hd.ne'] <;> ring

private theorem v_eq (t : ℝ) (ht : domain t) : v t = w t/L (w t) := by
  obtain ⟨hw,hw1,_⟩ := w_core t ht
  have hL := L_pos t ht
  have hP := P_pos t ht
  have hs := sub_pos.mpr (pow_lt_one₀ hw.le hw1 (by decide : (2:ℕ) ≠ 0))
  obtain ⟨hD,hD2⟩ := w_defects t ht
  have hc : v t^3 = (w t/L (w t))^3 := by
    calc
      _ = D t/D (t^2)^2 :=
        (eq_div_iff (pow_ne_zero 2 (D_pos _ (domain_pow ht 2 (by decide))).ne')).2
          (v_cube t ht)
      _ = _ := by
        rw [hD,hD2]
        field_simp [hw.ne',hL.ne',hP.ne',hs.ne'] <;> ring
  have hv := v_pos t ht
  have hz : 0 < w t/L (w t) := div_pos hw hL
  have hh : (v t-w t/L (w t))*
      (v t^2+v t*(w t/L (w t))+(w t/L (w t))^2)=0 := by
    linear_combination hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (by positivity))

private theorem w_hasDeriv (t : ℝ) (ht : domain t) :
    HasDerivAt w (w t*(1-w t^2)*K t/P (w t)) t := by
  obtain ⟨hw,hw1,_⟩ := w_core t ht
  have hP := P_pos t ht
  have hm := sub_pos.mpr hw1
  have hp : 0 < 1+w t := by positivity
  have hu2 : DifferentiableAt ℝ u (t^2) :=
    (u_deriv (domain_pow ht 2 (by decide))).differentiableAt
  have hpow : DifferentiableAt ℝ (fun x : ℝ => x^2) t :=
    (hasDerivAt_pow 2 t).differentiableAt
  have hy : DifferentiableAt ℝ (fun x : ℝ => u (x^2)) t :=
    hu2.comp (f := fun x : ℝ => x^2) t hpow
  have hd : HasDerivAt w (deriv w t) t :=
    ((u_deriv ht).differentiableAt.mul (hy.pow 2)).hasDerivAt
  let B : ℝ → ℝ := fun x => x*(1-x)^2/(1+x)^2
  have hB : HasDerivAt B ((1-w t)*P (w t)/(1+w t)^3) (w t) := by
    have hid := hasDerivAt_id' (w t)
    have hsub := (hasDerivAt_const (w t) (1:ℝ)).sub hid
    have hadd := (hasDerivAt_const (w t) (1:ℝ)).add hid
    have hh := (hid.mul (hsub.pow 2)).div (hadd.pow 2)
      (show (1+w t)^2 ≠ 0 from pow_ne_zero _ hp.ne')
    apply hh.congr_deriv
    change ((1*(1-w t)^2+w t*(2*(1-w t)^(2-1 : ℕ)*(0-1)))*
      (1+w t)^2-w t*(1-w t)^2*(2*(1+w t)^(2-1 : ℕ)*(0+1)))/
        ((1+w t)^2)^2 = _
    norm_num only [Nat.reduceSub,pow_one,one_mul,zero_sub,zero_add]
    unfold P
    field_simp [hp.ne'] <;> ring
  have hcomp := hB.comp t hd
  have hX : HasDerivAt (fun x => u x^5)
      (((1-w t)*P (w t)/(1+w t)^3)*deriv w t) t := by
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo (0:ℝ) 1 from ht)] with x hx
    exact (w_powers x hx).1
  have hX' : HasDerivAt (fun x => u x^5) (u t^5*K t) t := by
    apply ((u_deriv ht).pow 5).congr_deriv
    change (5:ℝ)*u t^(5-1 : ℕ)*dU t = _
    unfold dU
    norm_num only [Nat.reduceSub]
    ring
  have he := hX.deriv.symm.trans hX'.deriv
  have hcoef : 0 < (1-w t)*P (w t)/(1+w t)^3 :=
    div_pos (mul_pos hm hP) (pow_pos hp 3)
  have hsolve : deriv w t = (u t^5*K t)/((1-w t)*P (w t)/(1+w t)^3) :=
    (eq_div_iff hcoef.ne').2 (by simpa only [mul_comm] using he)
  apply hd.congr_deriv
  rw [hsolve,(w_powers t ht).1]
  field_simp [hm.ne',hp.ne',hP.ne'] <;> ring

/-- The normalization of the square root is fixed by positivity. -/
private theorem w_scale (t : ℝ) (ht : domain t) :
    (w t*(1-w t^2)*K t/P (w t))/L (w t) =
      Real.sqrt (v t)*f t^2*f (t^5)^2/Real.sqrt t := by
  obtain ⟨hw,hw1,_⟩ := w_core t ht
  have hL := L_pos t ht
  have hP := P_pos t ht
  have hv := v_pos t ht
  have ha := f_pos ht
  have hb := f_pos (domPow ht)
  have hs := sub_pos.mpr (pow_lt_one₀ hw.le hw1 (by decide : (2:ℕ) ≠ 0))
  have hst := Real.sqrt_pos.2 ht.1
  have hsv := Real.sqrt_pos.2 hv
  let M := v t*(1-w t^2)*K t/P (w t)
  let N := Real.sqrt (v t)*f t^2*f (t^5)^2/Real.sqrt t
  have hM : 0 < M := by
    unfold M K
    exact div_pos (mul_pos (mul_pos hv hs)
      (div_pos (pow_pos ha 5) (mul_pos ht.1 hb))) hP
  have hN : 0 < N := by
    unfold N
    exact div_pos (mul_pos (mul_pos hsv (pow_pos ha 2)) (pow_pos hb 2)) hst
  have hfactor : v t*(1-w t^2)^2/P (w t)^2*D t = 1 := by
    rw [v_eq t ht,(w_defects t ht).1]
    field_simp [hw.ne',hL.ne',hP.ne',hs.ne'] <;> ring
  have he : M^2 = N^2*(v t*(1-w t^2)^2/P (w t)^2*D t) := by
    unfold M N K D
    simp only [mul_pow,div_pow,Real.sq_sqrt ht.1.le,Real.sq_sqrt hv.le]
    field_simp [ht.1.ne',hb.ne',hP.ne'] <;> ring
  rw [hfactor,mul_one] at he
  have hzero : (M-N)*(M+N)=0 := by linear_combination he
  have hMN := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right
    (add_pos hM hN).ne')
  calc
    _ = M := by unfold M; rw [v_eq t ht]; ring
    _ = N := hMN

private theorem v_hasDeriv (t : ℝ) (ht : domain t) :
    HasDerivAt v ((1+w t^2)/L (w t)*
      (Real.sqrt (v t)*f t^2*f (t^5)^2/Real.sqrt t)) t := by
  have hL := L_pos t ht
  have hid := hasDerivAt_id' (w t)
  have hLd := ((hasDerivAt_const (w t) (1:ℝ)).add hid).sub (hid.pow 2)
  have hR : HasDerivAt (fun x : ℝ => x/L x) ((1+w t^2)/L (w t)^2) (w t) := by
    have hh := hid.div hLd (show 1+w t-w t^2 ≠ 0 from hL.ne')
    apply hh.congr_deriv
    change (1*(1+w t-w t^2)-w t*(0+1-(2:ℝ)*w t^(2-1 : ℕ)*1))/
      (1+w t-w t^2)^2 = _
    unfold L
    norm_num only [Nat.reduceSub,pow_one,one_mul,zero_add,mul_one]
    ring
  have hh := hR.comp t (w_hasDeriv t ht)
  have h' : HasDerivAt v (((1+w t^2)/L (w t)^2)*
      (w t*(1-w t^2)*K t/P (w t))) t := by
    apply hh.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo (0:ℝ) 1 from ht)] with x hx
    exact v_eq x hx
  apply h'.congr_deriv
  calc
    _ = (1+w t^2)/L (w t)*((w t*(1-w t^2)*K t/P (w t))/L (w t)) := by
      ring
    _ = _ := by rw [w_scale t ht]

private def c : ℝ := Real.rpow 5 (1/4 : ℝ)
private def m : ℝ := ch15Epsilon/Real.sqrt 5
private def X (t : ℝ) : ℝ := c*Real.sqrt (v t)
private def theta (t : ℝ) : ℝ := 2*Real.arctan (X t)
private def ell (x : ℝ) : ℝ := 1/Real.sqrt (1-m*Real.sin x^2)
private def H (t : ℝ) : ℝ := ch15Elliptic m 0 (theta t)/c
private def g (t : ℝ) : ℝ := f t^2*f (t^5)^2/Real.sqrt t

private theorem c_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
private theorem c_sq : c^2 = Real.sqrt 5 := by
  calc
    c^2 = (5 : ℝ) ^ ((1/4 : ℝ) * ((2 : ℕ) : ℝ)) :=
      (Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 5) (1/4 : ℝ) 2).symm
    _ = (5 : ℝ) ^ (1/2 : ℝ) :=
      congrArg (fun y : ℝ => (5 : ℝ)^y) (by norm_num)
    _ = Real.sqrt 5 := (Real.sqrt_eq_rpow 5).symm

private theorem c_scale : Real.rpow 5 (3/4 : ℝ) = Real.sqrt 5*c := by
  calc
    Real.rpow 5 (3/4 : ℝ) = (5 : ℝ) ^ (1/2+1/4 : ℝ) :=
      congrArg (fun y : ℝ => (5 : ℝ)^y) (by norm_num)
    _ = (5 : ℝ) ^ (1/2 : ℝ) * (5 : ℝ) ^ (1/4 : ℝ) :=
      Real.rpow_add (by norm_num : (0 : ℝ) < 5) (1/2) (1/4)
    _ = Real.sqrt 5*c :=
      congrArg (fun y : ℝ => y*c) (Real.sqrt_eq_rpow 5).symm

private theorem m_bounds : 0 < m ∧ m < 1 := by
  have hs := Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 5)
  have hs2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hs1 : 1 < Real.sqrt 5 := by nlinarith
  unfold m ch15Epsilon
  constructor
  · positivity
  · apply (div_lt_iff₀ hs).2
    linarith

private theorem ell_rad_pos (x : ℝ) : 0 < 1-m*Real.sin x^2 := by
  have hs : Real.sin x^2 ≤ 1 := by
    nlinarith only [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.cos x)]
  have hm := m_bounds
  exact sub_pos.mpr ((mul_le_of_le_one_right hm.1.le hs).trans_lt hm.2)

private theorem ell_cont : Continuous ell := by
  unfold ell
  exact continuous_const.div
    (continuous_const.sub ((Real.continuous_sin.pow 2).const_mul m)).sqrt
    (fun x => (Real.sqrt_pos.2 (ell_rad_pos x)).ne')

private theorem X_source (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    X t = c*Real.sqrt t*ch15Psi (t^5)/ch15Psi t := by
  have hp := psi_pos t (abs_disk t h0 h1)
  have hp5 := psi_pos (t^5) (abs_pow_disk (abs_disk t h0 h1) 5 (by decide))
  unfold X v
  rw [Real.sqrt_mul h0, Real.sqrt_sq (div_nonneg hp5.le hp.le)]
  ring

private theorem theta_rad (t : ℝ) (ht : domain t) :
    Real.sqrt (1-m*Real.sin (theta t)^2) =
      (1+w t^2)/(L (w t)*(1+X t^2)) := by
  let x := X t
  let s := Real.sqrt (5:ℝ)
  have hx : x^2=s*v t := by
    dsimp only [x,X,s]
    rw [mul_pow,c_sq,Real.sq_sqrt (v_pos t ht).le]
  have hs : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hs2 : s^2=5 := Real.sq_sqrt (by norm_num)
  have hL := L_pos t ht
  have hxx : 0 < 1+x^2 := by positivity
  have hss : 0 < Real.sqrt (1+x^2) := Real.sqrt_pos.2 hxx
  have hsin : Real.sin (2*Real.arctan x)=2*x/(1+x^2) := by
    rw [two_mul,Real.sin_add,Real.sin_arctan,Real.cos_arctan]
    calc
      _ = 2*x/(Real.sqrt (1+x^2))^2 := by field_simp [hss.ne'] <;> ring
      _ = _ := by rw [Real.sq_sqrt hxx.le]
  have hnum : (1+x^2)^2-4*m*x^2=((1+w t^2)/L (w t))^2 := by
    calc
      _ = 1-2*v t+5*v t^2 := by
        rw [hx]
        change (1+s*v t)^2-4*((s+1)/2/s)*(s*v t)=_
        rw [show 4*((s+1)/2/s)*(s*v t)=2*(s+1)*v t by
          field_simp [hs.ne'] <;> ring]
        linear_combination (v t)^2*hs2
      _ = _ := by
        rw [v_eq t ht]
        unfold L
        field_simp [show 1+w t-w t^2 ≠ 0 from hL.ne'] <;> ring
  change Real.sqrt (1-m*Real.sin (2*Real.arctan x)^2) =
    (1+w t^2)/(L (w t)*(1+x^2))
  rw [hsin]
  have he : 1-m*(2*x/(1+x^2))^2 =
      ((1+w t^2)/(L (w t)*(1+x^2)))^2 := by
    calc
      _ = ((1+x^2)^2-4*m*x^2)/(1+x^2)^2 := by
        field_simp [hxx.ne'] <;> ring
      _ = _ := by
        rw [hnum]
        field_simp [hL.ne',hxx.ne'] <;> ring
  rw [he, Real.sqrt_sq (div_nonneg (by positivity)
    (mul_nonneg hL.le hxx.le))]

private theorem H_deriv (t : ℝ) (ht : domain t) : HasDerivAt H (g t) t := by
  have hv := v_pos t ht
  have hL := L_pos t ht
  have hst := Real.sqrt_pos.2 ht.1
  have hsv := Real.sqrt_pos.2 hv
  have hc := c_pos
  have hxx : 0 < 1+X t^2 := by positivity
  have hw : 0 < 1+w t^2 := by positivity
  let d := (1+w t^2)/L (w t)*
    (Real.sqrt (v t)*f t^2*f (t^5)^2/Real.sqrt t)
  have hvd : HasDerivAt v d t := v_hasDeriv t ht
  have hx : HasDerivAt X (c*(1/(2*Real.sqrt (v t))*d)) t :=
    ((Real.hasDerivAt_sqrt hv.ne').comp t hvd).const_mul c
  have htheta : HasDerivAt theta (2*(1/(1+X t^2)*(c*(1/(2*Real.sqrt (v t))*d)))) t :=
    ((Real.hasDerivAt_arctan (X t)).comp t hx).const_mul 2
  have he := (ell_cont.integral_hasStrictDerivAt 0 (theta t)).hasDerivAt
  have hh := (he.comp t htheta).div_const c
  apply hh.congr_deriv
  change (1/Real.sqrt (1-m*Real.sin (theta t)^2)*
    (2*(1/(1+X t^2)*(c*(1/(2*Real.sqrt (v t))*d)))))/c = g t
  rw [theta_rad t ht]
  unfold d g
  field_simp [hc.ne',hL.ne',hst.ne',hsv.ne',hxx.ne',hw.ne'] <;> ring

private theorem H_cont (q : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) :
    ContinuousOn H (Icc 0 q) := by
  have hV : ContinuousOn v (Icc 0 q) := by
    intro t ht
    have ha := abs_disk t ht.1 (ht.2.trans_lt h1)
    have hb := abs_pow_disk ha 5 (by decide)
    have hpow : ContinuousAt (fun t : ℝ => t^5) t := by fun_prop
    have hpsi5 : ContinuousAt (fun t : ℝ => ch15Psi (t^5)) t :=
      ContinuousAt.comp' (f := fun t : ℝ => t^5) (x := t) (psi_cont _ hb) hpow
    have hh := continuousAt_id.mul ((hpsi5.div (psi_cont t ha) (psi_pos t ha).ne').pow 2)
    exact hh.continuousWithinAt
  have hx : ContinuousOn X (Icc 0 q) := continuous_const.continuousOn.mul hV.sqrt
  have htheta : ContinuousOn theta (Icc 0 q) :=
    continuous_const.continuousOn.mul (Real.continuous_arctan.comp_continuousOn hx)
  have hprim : Continuous (fun a : ℝ => ∫ x in 0..a, ell x) :=
    continuous_iff_continuousAt.mpr (fun a =>
      (ell_cont.integral_hasStrictDerivAt 0 a).hasDerivAt.continuousAt)
  exact (hprim.comp_continuousOn htheta).div_const c

private theorem H_zero : H 0 = 0 := by
  have hv : v 0=0 := by simp [v]
  simp [H,ch15Elliptic,theta,X,hv]

private theorem g_nonneg (t : ℝ) : 0 ≤ g t :=
  div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.sqrt_nonneg _)

-- The original entry, with the endpoint treated by the nonnegative-derivative FTC.
theorem main (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    IntervalIntegrable (fun t : ℝ => ch15F t ^ 2 * ch15F (t ^ 5) ^ 2 / Real.sqrt t) volume 0 q ∧
    Real.rpow 5 (3 / 4 : ℝ) * (∫ t in 0..q, ch15F t ^ 2 * ch15F (t ^ 5) ^ 2 / Real.sqrt t) = Real.sqrt 5 * ch15Elliptic (ch15Epsilon / Real.sqrt 5) 0 (2 * Real.arctan (Real.rpow 5 (1 / 4 : ℝ) * Real.sqrt q * ch15Psi (q ^ 5) / ch15Psi q)) := by
  have hc := H_cont q hq0 hq1
  have hd : ∀ t ∈ Ioo (0:ℝ) q, HasDerivAt H (g t) t := by
    intro t ht
    exact H_deriv t ⟨ht.1,ht.2.trans hq1⟩
  have hi : IntervalIntegrable g volume 0 q := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
    · simpa only [uIcc_of_le hq0] using hc
    · simpa only [min_eq_left hq0,max_eq_right hq0] using hd
    · intro t _
      exact g_nonneg t
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hq0 hc hd hi
  rw [H_zero,sub_zero] at hI
  change IntervalIntegrable g volume 0 q ∧
    Real.rpow 5 (3/4 : ℝ)*(∫ t in 0..q, g t) = _
  refine ⟨hi,?_⟩
  rw [hI,c_scale,H]
  have htheta : theta q =
      2*Real.arctan (c*Real.sqrt q*ch15Psi (q^5)/ch15Psi q) := by
    unfold theta
    rw [X_source q hq0 hq1]
  rw [htheta]
  change Real.sqrt 5*c*(ch15Elliptic m 0
    (2*Real.arctan (c*Real.sqrt q*ch15Psi (q^5)/ch15Psi q))/c) =
      Real.sqrt 5*ch15Elliptic m 0
        (2*Real.arctan (c*Real.sqrt q*ch15Psi (q^5)/ch15Psi q))
  field_simp [c_pos.ne'] <;> ring

end

end E1541C

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    IntervalIntegrable (fun t : ℝ => ch15F t ^ 2 * ch15F (t ^ 5) ^ 2 / Real.sqrt t) volume 0 q ∧
    Real.rpow 5 (3 / 4 : ℝ) * (∫ t in 0..q, ch15F t ^ 2 * ch15F (t ^ 5) ^ 2 / Real.sqrt t) = Real.sqrt 5 * ch15Elliptic (ch15Epsilon / Real.sqrt 5) 0 (2 * Real.arctan (Real.rpow 5 (1 / 4 : ℝ) * Real.sqrt q * ch15Psi (q ^ 5) / ch15Psi q)) := by
  exact E1541C.main q hq0 hq1