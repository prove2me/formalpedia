-- Prove2me | Definitions.hex_be.hex_55.Def_RNotes_PartI_Chapter05_ClassInvariant31Proof
-- name    : RNotes_PartI_Chapter05_ClassInvariant31Proof
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:17:11.01214+00:00
-- url     : https://prove2.me/theorems/be552e72-eec3-5b61-823b-e1170f0c1447
-- title:
--   Lost Notebook formalization support module PartI.Chapter05.ClassInvariant31Proof
-- statement:
--   Support module `RNotes.PartI.Chapter05.ClassInvariant31Proof` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 36 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter05.ClassInvariant31Proof of the rnote repository at 70aab5fc.

import Definitions.hex_6b.hex_a6.Def_RNotes_PartI_Chapter02_AlgebraicReciprocity
import Definitions.hex_f5.hex_f2.Def_RNotes_PartI_Chapter02_Euler251Products
import Definitions.hex_fa.hex_be.Def_RNotes_PartI_Chapter05_ThetaConstants
import Definitions.hex_ed.hex_a9.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_EulerAnalytic
import Definitions.hex_4d.hex_a6.Def_RNotes_PartIII_Chapter06_EulerConjugation
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
The discriminant -31 norm-eight cycle.  Only the degree-two eta identity,
Euler products and the already-proved eta S/T laws are used.
-/
namespace RNotes.PartI.Chapter05.ClassInvariant31Proof

open RNotes RNotes.PartI.Chapter02
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartIII.Chapter06
open RNotes.PartIII.Chapter06.Entry_6_4_3_Period
open Complex Filter Set Topology
open scoped BigOperators ComplexConjugate

local notation "E" => eulerDisk643
local notation "ER" => Euler251Products.E
local notation "eta" => EtaProductPhase.etaProduct
local notation "qN" => AlgebraicReciprocity.q
local notation "F" => AlgebraicReciprocity.F
local notation "H" => AlgebraicReciprocity.H

private lemma ec_qp (z : ℂ) : E z = qPochhammerInfinity z z := by
  unfold eulerDisk643 qPochhammerInfinity
  apply tprod_congr
  intro n
  simp only [qPochhammerFactor,pow_succ]
  ring

private lemma ec_cast (z : ℝ) (hz : |z| < 1) :
    E (z:ℂ) = (ER z:ℂ) := by
  rw [ec_qp, ← Euler251Products.poch_cast z z hz]

private lemma rq_eq (a b : ℝ) (hb : |b| < 1) :
    realQPoch a b = qPochR a b := by
  have h := congrArg Complex.re (Euler251Products.poch_cast a b hb)
  exact h.symm

private lemma smallpow (z : ℂ) (hz : ‖z‖ < 1) (n : ℕ) (hn : n ≠ 0) :
    ‖z^n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) hz hn

private lemma threeE (q : ℂ) (hq : ‖q‖ < 1) :
    E q * E (-q) * E (q^4) = E (q^2)^3 := by
  have hq2 := smallpow q hq 2 (by decide)
  have hA : E q = qPochhammerInfinity q (q^2)*E (q^2) := by
    simpa only [ec_qp,pow_two] using qPochhammerInfinity_even_odd q q hq
  have hn : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
  have hB : E (-q) = qPochhammerInfinity (-q) (q^2)*E (q^2) := by
    have h := qPochhammerInfinity_even_odd (-q) (-q) hn
    rw [neg_sq,show (-q)*(-q)=q^2 by ring] at h
    simpa only [ec_qp] using h
  have hC : E (q^2) = qPochhammerInfinity (q^2) (q^4)*E (q^4) := by
    have h := qPochhammerInfinity_even_odd (q^2) (q^2) hq2
    rw [show (q^2)^2=q^4 by ring,show q^2*q^2=q^4 by ring] at h
    simpa only [ec_qp] using h
  have hm := qPochhammerInfinity_mul_neg q (q^2) hq2
  rw [show (q^2)^2=q^4 by ring] at hm
  calc
    _ = (qPochhammerInfinity q (q^2)*qPochhammerInfinity (-q) (q^2))*
        E (q^2)^2*E (q^4) := by rw [hA,hB]; ring
    _ = E (q^2)^2*(qPochhammerInfinity (q^2) (q^4)*E (q^4)) := by rw [hm]; ring
    _ = _ := by rw [← hC]; ring

private lemma clear_real_quartic (q D V W a b c R : ℝ)
    (hD : D ≠ 0) (ha : a*D=V) (hb : b*V*W=D^2) (hc : c*D=W)
    (hR : R^4=q)
    (ht : (D*b^2)^4=(2*R*D*c^2)^4+(D*a^2)^4) :
    D^24=V^16*W^8+16*q*V^8*W^16 := by
  have ht' : D^4*(b^8-16*q*c^8-a^8)=0 := by
    rw [← hR]
    linear_combination ht
  have he := (mul_eq_zero.mp ht').resolve_left (pow_ne_zero 4 hD)
  have he' : b^8=16*q*c^8+a^8 := by linear_combination he
  calc
    D^24 = (b*V*W)^8*D^8 := by rw [hb]; ring
    _ = b^8*D^8*V^8*W^8 := by ring
    _ = (a*D)^8*V^8*W^8+16*q*V^8*(c*D)^8*W^8 := by rw [he']; ring
    _ = _ := by rw [ha,hc]; ring

private lemma real_quad (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    ER (q^2)^24=ER q^16*ER (q^4)^8+16*q*ER q^8*ER (q^4)^16 := by
  have hq : |q| < 1 := by simpa only [abs_of_pos hq0] using hq1
  have hq2 : |q^2| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg q) hq (by decide)
  have hq4 : |q^4| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg q) hq (by decide)
  let a := qPochR q (q^2)
  let b := qPochR (-q) (q^2)
  let c := qPochR (-(q^2)) (q^2)
  let D := ER (q^2)
  let V := ER q
  let W := ER (q^4)
  have hD : D ≠ 0 := (qPochR_pos _ _ hq2 hq2).ne'
  have ha : a*D=V := (qPochR_self_even_odd q hq).symm
  have hc : c*D=W := by
    have h := qPochR_neg_mul_self (q^2) hq2
    rw [show (q^2)^2=q^4 by ring] at h
    exact h
  have hm : a*b=qPochR (q^2) (q^4) := by
    apply Complex.ofReal_injective
    dsimp only [a,b]
    simp only [Complex.ofReal_mul,Euler251Products.poch_cast _ _ hq2,
      Euler251Products.poch_cast _ _ hq4,Complex.ofReal_neg,Complex.ofReal_pow]
    have h := qPochhammerInfinity_mul_neg (q:ℂ) ((q:ℂ)^2)
      (by rw [← Complex.ofReal_pow]; simpa only [Complex.norm_real,Real.norm_eq_abs] using hq2)
    rw [show ((q:ℂ)^2)^2=(q:ℂ)^4 by ring] at h
    exact h
  have hab : a*b*W=D := by
    rw [hm]
    have h := qPochR_self_even_odd (q^2) hq2
    rw [show (q^2)^2=q^4 by ring] at h
    exact h.symm
  have hb : b*V*W=D^2 := by
    calc
      _ = (a*b*W)*D := by rw [← ha]; ring
      _ = _ := by rw [hab]; ring
  have ht := theta_quartic q hq0 hq1
  rw [thetaThree_product q hq0 hq1,thetaTwo_product q hq0 hq1,
    thetaFour_product q hq0 hq1] at ht
  simp only [rq_eq _ _ hq2] at ht
  change (D*b^2)^4=(2*q^((1:ℝ)/4)*D*c^2)^4+(D*a^2)^4 at ht
  have hR : (q^((1:ℝ)/4))^4=q := by
    rw [← Real.rpow_mul_natCast hq0.le]
    norm_num
  exact clear_real_quartic q D V W a b c _ hD ha hb hc hR ht

private lemma real_quad_cast (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    E ((q:ℂ)^2)^24=E (q:ℂ)^16*E ((q:ℂ)^4)^8+
      16*(q:ℂ)*E (q:ℂ)^8*E ((q:ℂ)^4)^16 := by
  have hq : |q| < 1 := by simpa only [abs_of_pos hq0] using hq1
  have hq2 : |q^2| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg q) hq (by decide)
  have hq4 : |q^4| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg q) hq (by decide)
  rw [← Complex.ofReal_pow,← Complex.ofReal_pow,ec_cast q hq,
    ec_cast (q^2) hq2,ec_cast (q^4) hq4]
  exact_mod_cast real_quad q hq0 hq1

/-- Extend the already proved real theta quartic to the Euler disk. -/
private lemma complex_quad (q : ℂ) (hq : ‖q‖ < 1) :
    E (q^2)^24=E q^16*E (q^4)^8+16*q*E q^8*E (q^4)^16 := by
  let U := Metric.ball (0:ℂ) 1
  let L : ℂ → ℂ := fun z => E (z^2)^24
  let R : ℂ → ℂ := fun z => E z^16*E (z^4)^8+16*z*E z^8*E (z^4)^16
  have hE : DifferentiableOn ℂ E U := eulerDisk_differentiableOn643
  have hpow (n : ℕ) (hn : n ≠ 0) : DifferentiableOn ℂ (fun z => E (z^n)) U := by
    apply hE.comp (differentiable_id.pow n).differentiableOn
    intro z hz
    have hz' : ‖z‖ < 1 := by simpa only [U,Metric.mem_ball,dist_zero_right] using hz
    first | exact smallpow z hz' n hn | (have hsimpa_aux := smallpow z hz' n hn; simp only [U,Metric.mem_ball,dist_zero_right] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := smallpow z hz' n hn; simp only [U,Metric.mem_ball,dist_zero_right] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa only [U,Metric.mem_ball,dist_zero_right] using smallpow z hz' n hn
  have hL : DifferentiableOn ℂ L U := (hpow 2 (by decide)).pow 24
  have hR : DifferentiableOn ℂ R U := by
    dsimp only [R]
    have h16 : DifferentiableOn ℂ (fun z : ℂ => (16 : ℂ)*z) U := by
      fun_prop
    exact ((hE.pow 16).mul ((hpow 4 (by decide)).pow 8)).add
      ((h16.mul (hE.pow 8)).mul ((hpow 4 (by decide)).pow 16))
  have hopen : IsOpen U := Metric.isOpen_ball
  have hpre : IsPreconnected U := (convex_ball (0:ℂ) (1:ℝ)).isPreconnected
  have hz0 : (0:ℂ) ∈ U := by simp [U]
  have hcl : (0:ℂ) ∈ closure ({z | L z=R z} \ {(0:ℂ)}) := by
    apply mem_closure_iff_seq_limit.mpr
    let u : ℕ → ℝ := fun n => (1/2)*(1/((n:ℝ)+1))
    refine ⟨fun n => (u n:ℂ), ?_, ?_⟩
    · intro n
      have hu0 : 0 < u n := by dsimp [u]; positivity
      have hu1 : u n < 1 := by
        have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        have h : 1/((n:ℝ)+1) ≤ 1 :=
          (div_le_one (show 0 < (n : ℝ)+1 by linarith)).2 (by linarith)
        dsimp [u]
        linarith
      refine ⟨real_quad_cast (u n) hu0 hu1, ?_⟩
      simpa only [Set.mem_singleton_iff] using (Complex.ofReal_ne_zero.mpr hu0.ne')
    · have hu : Tendsto u atTop (𝓝 (0:ℝ)) := by
        simpa only [u,mul_zero] using
          (tendsto_const_nhds.mul
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)) :
              Tendsto (fun n : ℕ => (1/2:ℝ)*(1/((n:ℝ)+1))) atTop (𝓝 ((1/2:ℝ)*0)))
      simpa only [Function.comp_def,Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp hu
  have he := (hL.analyticOnNhd hopen).eqOn_of_preconnected_of_mem_closure
    (hR.analyticOnNhd hopen) hpre hz0 hcl
  exact he (by simpa only [U,Metric.mem_ball,dist_zero_right] using hq)

private noncomputable def nome (z : ℂ) : ℂ := exp ((Real.pi:ℂ)*I*z)
private noncomputable def pre (z : ℂ) : ℂ := exp ((Real.pi:ℂ)*I*z/24)
private noncomputable def phase : ℂ := exp ((Real.pi:ℂ)*I/24)

private lemma nome_small (z : ℂ) (hz : 0 < z.im) : ‖nome z‖ < 1 := by
  unfold nome
  rw [Complex.norm_exp]
  apply Real.exp_lt_one_iff.mpr
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,I_re,I_im]
  ring_nf
  exact neg_neg_of_pos (mul_pos Real.pi_pos hz)

private lemma eta_scale (z : ℂ) (n : ℕ) :
    eta ((n:ℂ)*z/2) = pre z ^ n * E (nome z ^ n) := by
  have h1 : exp ((Real.pi:ℂ)*I*((n:ℂ)*z/2)/12)=pre z^n := by
    unfold pre
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have h2 : exp (2*(Real.pi:ℂ)*I*((n:ℂ)*z/2))=nome z^n := by
    unfold nome
    rw [← Complex.exp_nat_mul]; congr 1; ring
  change exp ((Real.pi:ℂ)*I*((n:ℂ)*z/2)/12)*
      E (exp (2*(Real.pi:ℂ)*I*((n:ℂ)*z/2))) = _
  rw [h1,h2]

private lemma eta_half (z : ℂ) : eta (z/2)=pre z*E (nome z) := by
  simpa only [Nat.cast_one,one_mul,pow_one] using eta_scale z 1

private lemma eta_mid (z : ℂ) : eta z=pre z^2*E (nome z^2) := by
  have h := eta_scale z 2
  norm_num at h
  simpa only [show (2:ℂ)*z/2=z by ring] using h

private lemma eta_double (z : ℂ) : eta (2*z)=pre z^4*E (nome z^4) := by
  have h := eta_scale z 4
  norm_num at h
  simpa only [show (4:ℂ)*z/2=2*z by ring] using h

private lemma pre24 (z : ℂ) : pre z^24=nome z := by
  unfold pre nome
  rw [← Complex.exp_nat_mul]; congr 1; ring

private lemma phase2 : phase^2=EtaProductPhase.tFactor := by
  unfold phase EtaProductPhase.tFactor
  rw [← Complex.exp_nat_mul]; congr 1; ring

private lemma phase12 : phase^12=I := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  rw [show ((12 : ℕ) : ℂ)*((Real.pi:ℂ)*I/24)=(Real.pi:ℂ)/2*I by
    norm_num <;> ring, Complex.exp_pi_div_two_mul_I]

private lemma phaseNorm : normSq phase=1 := by
  have h : phase*conj phase=1 := by
    unfold phase
    rw [← Complex.exp_conj,← Complex.exp_add]
    have he : (Real.pi:ℂ)*I/24+conj ((Real.pi:ℂ)*I/24)=0 := by
      simp only [map_div₀,map_mul,map_ofNat,conj_ofReal,conj_I]
      ring
    rw [he,Complex.exp_zero]
  rw [Complex.mul_conj] at h
  exact_mod_cast h

private lemma eta_halfT (z : ℂ) :
    eta ((z+1)/2)=phase*pre z*E (-nome z) := by
  rw [eta_half]
  have h1 : pre (z+1)=phase*pre z := by
    unfold pre phase
    rw [← Complex.exp_add]; congr 1; ring
  have h2 : nome (z+1)=-nome z := by
    unfold nome
    rw [show (Real.pi:ℂ)*I*(z+1)=(Real.pi:ℂ)*I*z+(Real.pi:ℂ)*I by ring,
      Complex.exp_add,Complex.exp_pi_mul_I]
    ring
  rw [h1,h2]

private lemma eta_triple (z : ℂ) (hz : 0 < z.im) :
    eta ((z+1)/2)*eta (z/2)*eta (2*z)=phase*eta z^3 := by
  rw [eta_halfT,eta_half,eta_double,eta_mid]
  calc
    _ = phase*pre z^6*(E (nome z)*E (-nome z)*E (nome z^4)) := by ring
    _ = _ := by rw [threeE _ (nome_small z hz)]; ring

private lemma eta_quad (z : ℂ) (hz : 0 < z.im) :
    eta z^24=eta (z/2)^16*eta (2*z)^8+16*eta (z/2)^8*eta (2*z)^16 := by
  rw [eta_mid,eta_half,eta_double]
  calc
    _ = pre z^48*E (nome z^2)^24 := by ring
    _ = pre z^48*(E (nome z)^16*E (nome z^4)^8+
        16*nome z*E (nome z)^8*E (nome z^4)^16) := by
          rw [complex_quad _ (nome_small z hz)]
    _ = _ := by
      calc
        _ = pre z^48*(E (nome z)^16*E (nome z^4)^8)+
            16*(pre z^48*nome z)*E (nome z)^8*E (nome z^4)^16 := by ring
        _ = _ := by rw [← pre24 z]; ring

private lemma eta_conj (z : ℂ) : eta (-conj z)=conj (eta z) := by
  unfold EtaProductPhase.etaProduct
  rw [map_mul,EulerConjugation.conj_eulerProduct,EulerConjugation.conj_q,← Complex.exp_conj]
  congr 1
  simp only [map_div₀,map_mul,map_ofNat,conj_ofReal,conj_I]
  ring

private lemma eta_ne (z : ℂ) (hz : 0 < z.im) : eta z ≠ 0 := by
  rw [← EtaSTTransform.eta_eq_etaProduct]
  exact ModularForm.eta_ne_zero hz

private lemma real_nome (r : ℝ) (hr : 0 < r) : 0 < qN r ∧ qN r < 1 := by
  unfold AlgebraicReciprocity.q
  exact ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hr)⟩

private lemma eta_tau (r : ℝ) (hr : 0 < r) :
    eta ((1+(r:ℂ)*I)/2)=phase*(F r:ℂ) := by
  have hq0 := (real_nome r hr).1
  have hq1 := (real_nome r hr).2
  have hq : |-(qN r)| < 1 := by simpa only [abs_neg,abs_of_pos hq0] using hq1
  have harg : 2*(Real.pi:ℂ)*I*((1+(r:ℂ)*I)/2) =
      (Real.pi:ℂ)*I+((-Real.pi*r:ℝ):ℂ) := by
    calc
      _ = (Real.pi:ℂ)*I+(Real.pi:ℂ)*(r:ℂ)*(I*I) := by ring
      _ = _ := by rw [Complex.I_mul_I]; push_cast; ring
  have hq' : EtaProductPhase.q ((1+(r:ℂ)*I)/2) = (-(qN r):ℝ) := by
    unfold EtaProductPhase.q AlgebraicReciprocity.q
    rw [harg,Complex.exp_add,Complex.exp_pi_mul_I,← Complex.ofReal_exp]
    push_cast; ring
  have he : (Real.pi:ℂ)*I*((1+(r:ℂ)*I)/2)/12 =
      (Real.pi:ℂ)*I/24+((-Real.pi*r/24:ℝ):ℂ) := by
    calc
      _ = (Real.pi:ℂ)*I/24+(Real.pi:ℂ)*(r:ℂ)*(I*I)/24 := by ring
      _ = _ := by rw [Complex.I_mul_I]; push_cast; ring
  unfold EtaProductPhase.etaProduct
  rw [he,Complex.exp_add,hq',← Complex.ofReal_exp]
  change phase*(Real.exp (-Real.pi*r/24):ℂ)*E ((-(qN r):ℝ):ℂ) = _
  rw [ec_cast _ hq]
  unfold AlgebraicReciprocity.F f
  push_cast
  exact mul_assoc _ _ _

private lemma eta_ia (r : ℝ) (hr : 0 < r) : eta ((r:ℂ)*I)=(H r:ℂ) := by
  have hq := real_nome (2*r) (by positivity)
  have ha : |qN (2*r)| < 1 := by simpa only [abs_of_pos hq.1] using hq.2
  have he : (Real.pi:ℂ)*I*((r:ℂ)*I)/12 = ((-Real.pi*r/12:ℝ):ℂ) := by
    calc
      _ = (Real.pi:ℂ)*(r:ℂ)*(I*I)/12 := by ring
      _ = _ := by rw [Complex.I_mul_I]; push_cast; ring
  have hq' : EtaProductPhase.q ((r:ℂ)*I)=(qN (2*r):ℂ) := by
    have hh : 2*(Real.pi:ℂ)*I*((r:ℂ)*I)=((-Real.pi*(2*r):ℝ):ℂ) := by
      calc
        _ = 2*(Real.pi:ℂ)*(r:ℂ)*(I*I) := by ring
        _ = _ := by rw [Complex.I_mul_I]; push_cast; ring
    unfold EtaProductPhase.q AlgebraicReciprocity.q
    rw [hh,← Complex.ofReal_exp]
  unfold EtaProductPhase.etaProduct
  rw [he,← Complex.ofReal_exp,hq']
  change (Real.exp (-Real.pi*r/12):ℂ)*E (qN (2*r):ℂ)=_
  rw [ec_cast _ ha]
  unfold AlgebraicReciprocity.H
  push_cast
  rfl

private lemma eta_two_tau (r : ℝ) (hr : 0 < r) :
    eta (2*((1+(r:ℂ)*I)/2))=phase^2*(H r:ℂ) := by
  rw [show 2*((1+(r:ℂ)*I)/2)=(r:ℂ)*I+1 by ring,
    EtaProductPhase.etaProduct_T,eta_ia r hr,phase2]

private lemma scale_quartic (a b c k : ℂ) (hk : k ≠ 0)
    (hh : a^24=b^16*c^8+16*b^8*c^16) :
    (a/k)^24=(b/k)^16*(c/k)^8+16*(b/k)^8*(c/k)^16 := by
  calc
    _ = a^24/k^24 := div_pow _ _ _
    _ = (b^16*c^8+16*b^8*c^16)/k^24 := by rw [hh]
    _ = _ := by field_simp [hk] <;> ring

private lemma sFactor_eighth (r : ℝ) (hr2 : r^2=31) :
    EtaSPhase.sFactor (((1+(r:ℂ)*I)/2-1)/2)^8 =
      (97+15*(r:ℂ)*I)/32 := by
  have hrC : (r:ℂ)^2=31 := by exact_mod_cast hr2
  rw [show (8:ℕ)=2*4 by decide,pow_mul,EtaSPhase.sFactor_sq]
  have h : -I*(((1+(r:ℂ)*I)/2-1)/2)=((r:ℂ)+I)/4 := by
    calc
      _ = (I-(r:ℂ)*(I*I))/4 := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [h]
  calc
    _ = (((r:ℂ)^2+2*(r:ℂ)*I+Complex.I^2)^2)/256 := by ring
    _ = (30+2*(r:ℂ)*I)^2/256 := by rw [hrC,Complex.I_sq]; ring
    _ = (900+120*(r:ℂ)*I+4*(r:ℂ)^2*Complex.I^2)/256 := by ring
    _ = _ := by rw [hrC,Complex.I_sq]; ring

/-- Pure algebra of the normalized eta values on the norm-eight cycle. -/
private lemma norm_cycle_algebra (r x h : ℝ) (p b c : ℂ)
    (hr2 : r^2=31) (hx0 : 0 < x) (hslt : x^8 < 1/16)
    (hx : x=Real.sqrt 2*h) (hp12 : p^12=I) (hpn : normSq p=1)
    (hbn : normSq b*h=1)
    (h0 : p^24=b^16*(p^2*(h:ℂ))^8+16*b^8*(p^2*(h:ℂ))^16)
    (h1 : b^24=c^16*p^8+16*c^8*p^16)
    (hc : c^8=((97+15*(r:ℂ)*I)/32)*conj (b^8)) :
    x^3+x-1=0 := by
  let s := x^8
  let j := p^4
  let K : ℂ := (97+15*(r:ℂ)*I)/32
  let v := b^8/j
  have hs0 : 0 < s := pow_pos hx0 _
  have hs8 : s=16*h^8 := by
    have htwo : (Real.sqrt 2)^8=16 := by
      rw [show (8:ℕ)=2*4 by decide,pow_mul,Real.sq_sqrt (by norm_num)]
      norm_num
    dsimp only [s]
    rw [hx,mul_pow,htwo]
  have hsC : (s:ℂ)=16*(h:ℂ)^8 := by exact_mod_cast hs8
  have hj3 : j^3=I := by
    calc j^3=p^12 := by dsimp [j]; ring
         _=I := hp12
  have hj6 : j^6=-1 := by
    rw [show (6:ℕ)=3*2 by decide,pow_mul,hj3,Complex.I_sq]
  have hj9 : j^9=-I := by
    rw [show (9:ℕ)=6+3 by decide,pow_add,hj6,hj3]; ring
  have hjn : normSq j=1 := by dsimp [j]; rw [map_pow,hpn,one_pow]
  have hj0 : j ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hjn
    norm_num at hjn
  have hjc : conj j*j=1 := by rw [mul_comm,Complex.mul_conj,hjn,Complex.ofReal_one]
  have hb8 : b^8=j*v := by dsimp [v]; field_simp [hj0]
  have hn : normSq v=(normSq b)^8 := by
    dsimp [v]; rw [Complex.normSq_div,map_pow,hjn,div_one]
  have hns : s*normSq v=16 := by
    rw [hs8,hn]
    calc _=16*(normSq b*h)^8 := by ring
         _=16 := by rw [hbn]; norm_num
  have hv0 : v ≠ 0 := by
    intro hz
    rw [hz,map_zero,mul_zero] at hns
    norm_num at hns
  have hvn0 : normSq v ≠ 0 := fun hn => hv0 (Complex.normSq_eq_zero.mp hn)
  have h0' : (-1:ℂ)=(j*v)^2*(j^4*(h:ℂ)^8)+16*(j*v)*(j^8*(h:ℂ)^16) := by
    calc
      _ = p^24 := by rw [show (24:ℕ)=12*2 by decide,pow_mul,hp12,Complex.I_sq]
      _ = _ := h0
      _ = _ := by rw [← hb8]; dsimp [j]; ring
  have h0r : (j*v)^2*(j^4*(h:ℂ)^8)+16*(j*v)*(j^8*(h:ℂ)^16) =
      -(v^2*(h:ℂ)^8+16*I*v*(h:ℂ)^16) := by
    calc
      _ = j^6*v^2*(h:ℂ)^8+16*j^9*v*(h:ℂ)^16 := by ring
      _ = _ := by rw [hj6,hj9]; ring
  rw [h0r] at h0'
  have hsv : (s:ℂ)*v^2+I*(s:ℂ)^2*v=16 := by
    rw [hsC]
    linear_combination 16*h0'
  have hnsC : (s:ℂ)*(normSq v:ℂ)=16 := by exact_mod_cast hns
  have hvbar : v+I*(s:ℂ)=conj v := by
    apply mul_left_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hs0.ne') hv0)
    calc
      (s:ℂ)*v*(v+I*(s:ℂ))=(s:ℂ)*v^2+I*(s:ℂ)^2*v := by ring
      _=16 := hsv
      _=(s:ℂ)*v*conj v := by rw [mul_assoc,Complex.mul_conj,hnsC]
  have hvim : v.im = -s/2 := by
    have he := congrArg Complex.im hvbar
    simp only [Complex.add_im,Complex.mul_im,I_re,I_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,one_mul,zero_add,Complex.conj_im] at he
    linarith
  have hc8 : c^8=K*(conj j*conj v) := by
    change c^8=K*conj (b^8) at hc
    rw [hc,hb8,map_mul]
  have h1' : (j*v)^3=(K*(conj j*conj v))^2*j^2+
      16*(K*(conj j*conj v))*j^4 := by
    calc
      _=b^24 := by rw [← hb8]; ring
      _=_ := h1
      _=_ := by rw [← hc8]; dsimp [j]; ring
  have h1r : (K*(conj j*conj v))^2*j^2+16*(K*(conj j*conj v))*j^4 =
      K^2*(conj v)^2+16*I*K*conj v := by
    calc
      _=K^2*(conj v)^2*(conj j*j)^2+16*K*conj v*(conj j*j)*j^3 := by ring
      _=_ := by rw [hjc,hj3]; ring
  rw [mul_pow,hj3,h1r] at h1'
  have hi : (-I:ℂ)*I=1 := by rw [neg_mul,Complex.I_mul_I]; norm_num
  have hv3 : v^3=K*conj v*(16-I*K*conj v) := by
    calc
      _=(-I)*(I*v^3) := by rw [← mul_assoc,hi,one_mul]
      _=(-I)*(K^2*(conj v)^2+16*I*K*conj v) := by rw [h1']
      _=K*conj v*(16-I*K*conj v) := by
        calc
          _= -(I*K^2*(conj v)^2)+16*((-I)*I)*K*conj v := by ring
          _=_ := by rw [hi]; ring
  have hKn : normSq K=16 := by
    dsimp [K]
    norm_num [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.add_re,
      Complex.add_im,Complex.div_natCast_re,Complex.div_natCast_im]
    nlinarith only [hr2]
  have hnv := congrArg normSq hv3
  simp only [map_pow,map_mul,hKn,Complex.normSq_conj] at hnv
  have hnv' : normSq v^2=16*normSq (16-I*K*conj v) := by
    have hh : normSq v*(normSq v^2-16*normSq (16-I*K*conj v))=0 := by
      linear_combination hnv
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hvn0)
  have hnK : normSq (I*K*conj v)=16*normSq v := by
    rw [map_mul,map_mul,Complex.normSq_I,hKn,Complex.normSq_conj,one_mul]
  have hre : (I*K*conj v).re=-(97*s/2+15*r*v.re)/32 := by
    dsimp [K]
    norm_num [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.div_natCast_re,Complex.div_natCast_im,Complex.conj_re,Complex.conj_im,hvim] <;> ring
  have hnexpr : normSq (16-I*K*conj v)=256+16*normSq v+97*s/2+15*r*v.re := by
    rw [Complex.normSq_sub,hnK]
    have hxre : ((16:ℂ)*conj (I*K*conj v)).re=16*(I*K*conj v).re := by
      norm_num [Complex.mul_re,Complex.conj_re,Complex.conj_im] <;> ring
    rw [hxre,hre]
    norm_num [Complex.normSq_ofReal] <;> ring
  rw [hnexpr] at hnv'
  have hlin : 32-512*s-512*s^2-97*s^3=30*r*v.re*s^2 := by
    linear_combination (s^2/8)*hnv'-((s*normSq v+16)/8)*hns+32*s*hns
  have hva : 4*s*v.re^2+s^3=64 := by
    rw [Complex.normSq_apply,hvim] at hns
    linear_combination 4*hns
  have hsq := congrArg (fun a : ℝ => a^2) hlin
  have hp : (32-512*s-512*s^2-97*s^3)^2-446400*s^3+6975*s^6=0 := by
    linear_combination hsq+900*v.re^2*s^4*hr2+6975*s^3*hva
  have hfactors : (s^3+6*s^2+21*s-1)*(16*s^3+s^2+11*s-1)=0 := by
    linear_combination hp/1024
  have hslt' : s < 1/16 := hslt
  have h2 : s^2 < (1/16:ℝ)^2 := pow_lt_pow_left₀ hslt' hs0.le (by decide)
  have h3 : s^3 < (1/16:ℝ)^3 := pow_lt_pow_left₀ hslt' hs0.le (by decide)
  have hneg : 16*s^3+s^2+11*s-1 < 0 := by linarith only [hslt',h2,h3]
  have hfirst := (mul_eq_zero.mp hfactors).resolve_right hneg.ne
  let u := (s+2)/3
  have hu0 : 0 < u := by dsimp [u]; positivity
  have huc : u^3+u-1=0 := by dsimp [u]; linear_combination hfirst/27
  have hu8 : u^8=s := by
    have he : u^8-3*u+2=0 := by
      linear_combination (u^5-u^3+u^2+u-2)*huc
    have hl : 3*u=s+2 := by dsimp [u]; ring
    linarith only [he,hl]
  have he8 : x^8=u^8 := hu8.symm
  have hxu : x=u := by
    rcases lt_trichotomy x u with hlt|heq|hgt
    · exact False.elim ((ne_of_lt (pow_lt_pow_left₀ hlt hx0.le (n:=8) (by decide))) he8)
    · exact heq
    · exact False.elim ((ne_of_gt (pow_lt_pow_left₀ hgt hu0.le (n:=8) (by decide))) he8)
  rw [hxu]
  exact huc

private lemma cycle31 (x : ℝ) (hx0 : 0 < x) (hxlt : x^8 < 1/16)
    (hx : x=Real.sqrt 2*H (Real.sqrt 31)/F (Real.sqrt 31)) :
    x^3+x-1=0 := by
  let r := Real.sqrt 31
  let w : ℂ := (1+(r:ℂ)*I)/2
  let z : ℂ := (w-1)/2
  let h : ℝ := H r/F r
  let b : ℂ := eta (w/2)/(F r:ℂ)
  let c : ℂ := eta (w/4)/(F r:ℂ)
  have hr : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hr2 : r^2=31 := Real.sq_sqrt (by norm_num)
  have hrC : (r:ℂ)^2=31 := by exact_mod_cast hr2
  have hF : F r ≠ 0 := (AlgebraicReciprocity.F_pos hr).ne'
  have hFC : (F r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hF
  have hw : 0 < w.im := by
    dsimp [w]; norm_num [Complex.add_im,Complex.mul_im,Complex.div_natCast_im]; positivity
  have hw2 : 0 < (w/2).im := by simpa only [Complex.div_ofNat_im] using half_pos hw
  have hz : 0 < z.im := by
    change 0 < ((w-1)/2).im
    simpa only [Complex.div_ofNat_im,Complex.sub_im,Complex.one_im,sub_zero] using half_pos hw
  have hz0 : z ≠ 0 := by intro he; rw [he,Complex.zero_im] at hz; exact (lt_irrefl _ hz)
  have ha : eta w=phase*(F r:ℂ) := eta_tau r hr
  have hd : eta (2*w)=phase^2*(H r:ℂ) := eta_two_tau r hr
  have htrans : (w+1)/2= -conj (w/2)+1 := by
    apply Complex.ext <;> dsimp [w] <;>
      norm_num [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
        Complex.div_natCast_re,Complex.div_natCast_im,Complex.conj_re,Complex.conj_im] <;> ring
  have hzconj : z= -conj (w/2) := by
    apply Complex.ext <;> dsimp [z,w] <;>
      norm_num [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
        Complex.mul_re,Complex.mul_im,Complex.div_natCast_re,Complex.div_natCast_im,
        Complex.conj_re,Complex.conj_im] <;> ring
  have hphase0 : phase ≠ 0 := Complex.exp_ne_zero _
  have htr := eta_triple w hw
  rw [htrans,EtaProductPhase.etaProduct_T,eta_conj,← phase2,ha,hd] at htr
  have hprod : conj (eta (w/2))*eta (w/2)*(H r:ℂ)=(F r:ℂ)^3 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 hphase0)
    linear_combination htr
  have hnormB : normSq (eta (w/2))*H r=F r^3 := by
    have hp := hprod
    rw [mul_comm (conj (eta (w/2))) (eta (w/2)),Complex.mul_conj] at hp
    exact_mod_cast hp
  have hbn : normSq b*h=1 := by
    dsimp [b,h]
    rw [Complex.normSq_div,Complex.normSq_ofReal]
    field_simp [hF]
    linear_combination hnormB
  have haw : eta w/(F r:ℂ)=phase := by rw [ha]; field_simp [hFC]
  have hdw : eta (2*w)/(F r:ℂ)=phase^2*(h:ℂ) := by
    rw [hd]
    dsimp [h]
    push_cast
    ring
  have h0 := scale_quartic (eta w) (eta (w/2)) (eta (2*w)) (F r:ℂ) hFC (eta_quad w hw)
  rw [haw,hdw] at h0
  change phase^24=b^16*(phase^2*(h:ℂ))^8+16*b^8*(phase^2*(h:ℂ))^16 at h0
  have h1' := eta_quad (w/2) hw2
  rw [show w/2/2=w/4 by ring,show 2*(w/2)=w by ring] at h1'
  have h1 := scale_quartic (eta (w/2)) (eta (w/4)) (eta w) (F r:ℂ) hFC h1'
  rw [haw] at h1
  change b^24=c^16*phase^8+16*c^8*phase^16 at h1
  have hwprod : w*(w-1)=-8 := by
    dsimp [w]
    calc
      _=(((r:ℂ)^2)*Complex.I^2-1)/4 := by ring
      _=_ := by rw [hrC,Complex.I_sq]; norm_num
  have hinv : -1/z=w/4 := by
    apply (div_eq_iff hz0).2
    calc
      _=(-1:ℂ) := rfl
      _=w*(w-1)/8 := by rw [hwprod]; norm_num
      _=(w/4)*z := by dsimp [z]; ring
  have hS : eta (-1/z)=EtaSPhase.sFactor z*eta z := by
    simpa only [← EtaSTTransform.eta_eq_etaProduct,EtaSPhase.sFactor] using EtaSTTransform.eta_S hz
  rw [hinv] at hS
  have hc' : c=EtaSPhase.sFactor z*conj b := by
    have hzeta : eta z = conj (eta (w/2)) := by rw [hzconj,eta_conj]
    dsimp only [c,b]
    rw [hS,hzeta]
    simp only [map_div₀,conj_ofReal]
    ring
  have hc8 : c^8=((97+15*(r:ℂ)*I)/32)*conj (b^8) := by
    rw [hc',mul_pow,map_pow]
    have he := sFactor_eighth r hr2
    change EtaSPhase.sFactor z^8=(97+15*(r:ℂ)*I)/32 at he
    rw [he]
  have hx' : x=Real.sqrt 2*h := by dsimp [h,r]; rw [hx]; ring
  exact norm_cycle_algebra r x h phase b c hr2 hx0 hxlt hx' phase12 phaseNorm hbn h0 h1 hc8

private lemma exp_bound31 :
    256 < Real.exp (Real.pi*Real.sqrt 31/3) := by
  have hr0 : 0 ≤ Real.sqrt 31 := Real.sqrt_nonneg _
  have hr2 : (Real.sqrt 31)^2=31 := Real.sq_sqrt (by norm_num)
  have hr : (11/2:ℝ) < Real.sqrt 31 := by
    by_contra! hn
    have hp := pow_le_pow_left₀ hr0 hn 2
    nlinarith only [hp,hr2]
  have hpi : (157/50:ℝ) < Real.pi := by linarith only [Real.pi_gt_d2]
  have hp : 0 < (Real.pi-157/50)*(Real.sqrt 31-11/2) :=
    mul_pos (sub_pos.mpr hpi) (sub_pos.mpr hr)
  have harg : (17/3:ℝ) < Real.pi*Real.sqrt 31/3 := by
    nlinarith only [hp,hpi,hr]
  have he : 256 < Real.exp (17/3:ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (x:=(17/3:ℝ)) (by norm_num) 10
    have hh : (256:ℝ) < ∑ i ∈ Finset.range 10, (17/3:ℝ)^i/i.factorial := by
      norm_num [Finset.sum_range_succ,Nat.factorial_succ]
    exact hh.trans_le h
  exact he.trans (Real.exp_lt_exp.mpr harg)

/-- The exact product at the nome exp(-pi sqrt(31)). -/
theorem value31 :
    let r := Real.sqrt 31
    let q := qN r
    let x := Real.sqrt 2*Real.exp (-Real.pi*r/24)*
      (qPochhammerInfinity (q:ℂ) (-(q:ℂ))).re
    x^3+x-1=0 := by
  let r := Real.sqrt 31
  let q := qN r
  let x := Real.sqrt 2*Real.exp (-Real.pi*r/24)*
      (qPochhammerInfinity (q:ℂ) (-(q:ℂ))).re
  have hr : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hq : 0 < q ∧ q < 1 := real_nome r hr
  have hqabs : |q| < 1 := by simpa only [abs_of_pos hq.1] using hq.2
  have hnq : |-q| < 1 := by simpa only [abs_neg] using hqabs
  have hq2 : |q^2| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg q) hqabs (by decide)
  have hF : F r ≠ 0 := (AlgebraicReciprocity.F_pos hr).ne'
  have hc := congrArg Complex.re (Euler251Products.poch_cast q (-q) hnq)
  simp only [Complex.ofReal_re,Complex.ofReal_neg] at hc
  have hp := qPochR_neg_mul_self (-q) hnq
  rw [neg_neg,neg_sq] at hp
  change qPochR q (-q)*ER (-q)=ER (q^2) at hp
  have hx : x=Real.sqrt 2*H r/F r := by
    apply (eq_div_iff hF).2
    have hF' : F r=Real.exp (-Real.pi*r/24)*ER (-q) := rfl
    have hqpow : qN (2*r)=q^2 := by
      dsimp [q,AlgebraicReciprocity.q]
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hH' : H r=Real.exp (-Real.pi*r/12)*ER (q^2) := by
      unfold AlgebraicReciprocity.H
      rw [hqpow]
    have hExp : Real.exp (-Real.pi*r/24)*Real.exp (-Real.pi*r/24)=Real.exp (-Real.pi*r/12) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp [x]
    rw [← hc,hF',hH']
    calc
      _=Real.sqrt 2*(Real.exp (-Real.pi*r/24)*Real.exp (-Real.pi*r/24))*
        (qPochR q (-q)*ER (-q)) := by ring
      _=_ := by rw [hExp,hp]; exact mul_assoc _ _ _
  have hx0 : 0 < x := by
    rw [hx]
    exact div_pos
      (mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)) (AlgebraicReciprocity.H_pos hr))
      (AlgebraicReciprocity.F_pos hr)
  have hrec : qPochR q (-q)*qPochR (-q) (q^2)=1 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_mul,Complex.ofReal_one,
      Euler251Products.poch_cast _ _ hnq,Euler251Products.poch_cast _ _ hq2,
      Complex.ofReal_neg,Complex.ofReal_pow]
    exact alternating_product_mul (q:ℂ)
      (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hqabs)
  have hbig : 1 ≤ qPochR (-q) (q^2) := by
    have hfin : ∀ N : ℕ, (1 : ℝ) ≤
        ∏ n ∈ Finset.range N, (1 - (-q)*(q^2)^n) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.prod_range_succ]
        have hh : 0 ≤ q*(q^2)^N := mul_nonneg hq.1.le (pow_nonneg (sq_nonneg q) N)
        have hf : 1 ≤ 1 - (-q)*(q^2)^N := by linarith
        exact ih.trans (le_mul_of_one_le_right ((zero_le_one : (0 : ℝ) ≤ 1).trans ih) hf)
    have ht : Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, (1 - (-q)*(q^2)^n))
        atTop (𝓝 (qPochR (-q) (q^2))) :=
      (qPochR_multipliable (-q) (q^2) hq2).hasProd.tendsto_prod_nat
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds ht hfin
  have hP0 : 0 < qPochR q (-q) := qPochR_pos q (-q) hqabs hnq
  have hP1 : qPochR q (-q) ≤ 1 := by
    calc
      _ ≤ qPochR q (-q)*qPochR (-q) (q^2) := le_mul_of_one_le_right hP0.le hbig
      _ = 1 := hrec
  have hxle : x ≤ Real.sqrt 2*Real.exp (-Real.pi*r/24) := by
    dsimp only [x]
    rw [← hc]
    exact mul_le_of_le_one_right (by positivity) hP1
  have hpow := pow_le_pow_left₀ hx0.le hxle 8
  have hslt : x^8 < 1/16 := by
    have htwo : (Real.sqrt 2)^8=16 := by
      rw [show (8:ℕ)=2*4 by decide,pow_mul,Real.sq_sqrt (by norm_num)]
      norm_num
    have he : (Real.exp (-Real.pi*r/24))^8=Real.exp (-(Real.pi*r/3)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    calc
      _ ≤ (Real.sqrt 2*Real.exp (-Real.pi*r/24))^8 := hpow
      _ = 16/Real.exp (Real.pi*r/3) := by rw [mul_pow,htwo,he,Real.exp_neg]; ring
      _ < 1/16 := by
        apply (div_lt_iff₀ (Real.exp_pos _)).2
        have h := exp_bound31
        change 256 < Real.exp (Real.pi*r/3) at h
        linarith
  change x^3+x-1=0
  exact cycle31 x hx0 hslt hx

end RNotes.PartI.Chapter05.ClassInvariant31Proof


