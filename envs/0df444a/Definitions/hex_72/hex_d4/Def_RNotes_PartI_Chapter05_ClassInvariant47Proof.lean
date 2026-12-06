-- Prove2me | Definitions.hex_72.hex_d4.Def_RNotes_PartI_Chapter05_ClassInvariant47Proof
-- name    : RNotes_PartI_Chapter05_ClassInvariant47Proof
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:17:59.556424+00:00
-- url     : https://prove2.me/theorems/72d47bec-ff6e-53ef-9aef-05c1d33f7efa
-- title:
--   Lost Notebook formalization support module PartI.Chapter05.ClassInvariant47Proof
-- statement:
--   Support module `RNotes.PartI.Chapter05.ClassInvariant47Proof` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 49 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter05.ClassInvariant47Proof of the rnote repository at 70aab5fc.

import Definitions.hex_80.hex_23.Def_RNotes_PartI_Chapter05_ClassInvariant47Algebra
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
Degree-two eta identities for the discriminant -47 cycle.
The preliminary lemmas are copied from the accepted ClassInvariant39Proof.
-/
namespace RNotes.PartI.Chapter05.ClassInvariant47Proof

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


set_option maxHeartbeats 2000000

private lemma phase24 : phase^24 = -1 := by
  rw [show (24:ℕ)=12*2 by decide,pow_mul,phase12,Complex.I_sq]

private lemma phase16 :
    phase^16 = (-1+(Real.sqrt 3:ℂ)*I)/2 := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  rw [show ((16:ℕ):ℂ)*((Real.pi:ℂ)*I/24)=
      ((2*Real.pi/3:ℝ):ℂ)*I by push_cast; ring]
  have hc : Real.cos (2*Real.pi/3) = -1/2 := by
    rw [show 2*Real.pi/3=Real.pi-Real.pi/3 by ring,
      Real.cos_sub,Real.cos_pi,Real.sin_pi,Real.cos_pi_div_three]
    norm_num
  have hs : Real.sin (2*Real.pi/3) = Real.sqrt 3/2 := by
    rw [show 2*Real.pi/3=Real.pi-Real.pi/3 by ring,
      Real.sin_sub,Real.sin_pi,Real.cos_pi,Real.sin_pi_div_three]
    norm_num
  apply Complex.ext
  · simp [Complex.exp_re,Complex.mul_re,Complex.mul_im,Complex.add_re,
      Complex.div_natCast_re,hc]
  · simp [Complex.exp_im,Complex.mul_re,Complex.mul_im,Complex.add_im,
      Complex.div_natCast_im,hs]

private lemma sf8 (z : ℂ) : EtaSPhase.sFactor z^8=z^4 := by
  rw [show (8:ℕ)=2*4 by decide,pow_mul,EtaSPhase.sFactor_sq]
  have hi : (-I:ℂ)^4=1 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,neg_sq,Complex.I_sq]
    norm_num
  rw [mul_pow,hi,one_mul]

private lemma etaS39 (z : ℂ) (hz : 0 < z.im) :
    eta (-1/z)=EtaSPhase.sFactor z*eta z := by
  simpa only [← EtaSTTransform.eta_eq_etaProduct,EtaSPhase.sFactor]
    using EtaSTTransform.eta_S hz

private lemma tau_pos (r : ℝ) (hr : 0 < r) :
    0 < (AlgebraicReciprocity.tau r).im := by
  unfold AlgebraicReciprocity.tau
  norm_num [Complex.add_im,Complex.mul_im,Complex.div_natCast_im]
  positivity

private noncomputable def V (r : ℝ) : ℂ :=
  (eta (AlgebraicReciprocity.tau r/2)/(F r:ℂ))^8/phase^4

private lemma V_form (r : ℝ) (hr : 0 < r) :
    V r*(phase^4*(F r:ℂ)^8)=eta (AlgebraicReciprocity.tau r/2)^8 := by
  have hf : (F r:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (AlgebraicReciprocity.F_pos hr).ne'
  have hp : phase ≠ 0 := Complex.exp_ne_zero _
  unfold V
  field_simp [hf,hp] <;> ring

/-- At a half-line point, the eta triple and the eta quartic give
both a norm relation and a signed imaginary-part relation. -/
private lemma half_data (r : ℝ) (hr : 0 < r) :
    normSq (eta (AlgebraicReciprocity.tau r/2))*H r=F r^3 ∧
      normSq (V r)*(V r).im = -8 := by
  let w := AlgebraicReciprocity.tau r
  let h : ℝ := H r/F r
  let b : ℂ := eta (w/2)/(F r:ℂ)
  let j : ℂ := phase^4
  let X : ℂ := b^8/j
  have hw : 0 < w.im := tau_pos r hr
  have hF : F r ≠ 0 := (AlgebraicReciprocity.F_pos hr).ne'
  have hFC : (F r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hF
  have ha : eta w=phase*(F r:ℂ) := eta_tau r hr
  have hd : eta (2*w)=phase^2*(H r:ℂ) := eta_two_tau r hr
  have htrans : (w+1)/2= -conj (w/2)+1 := by
    apply Complex.ext <;> dsimp [w,AlgebraicReciprocity.tau] <;>
      norm_num [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
        Complex.div_natCast_re,Complex.div_natCast_im,Complex.conj_re,
        Complex.conj_im] <;> ring
  have hp0 : phase ≠ 0 := Complex.exp_ne_zero _
  have htr := eta_triple w hw
  rw [htrans,EtaProductPhase.etaProduct_T,eta_conj,← phase2,ha,hd] at htr
  have hprod : conj (eta (w/2))*eta (w/2)*(H r:ℂ)=(F r:ℂ)^3 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 hp0)
    linear_combination htr
  have hnormB : normSq (eta (w/2))*H r=F r^3 := by
    have hp := hprod
    rw [mul_comm (conj (eta (w/2))) (eta (w/2)),Complex.mul_conj] at hp
    exact_mod_cast hp
  refine ⟨hnormB,?_⟩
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
  have h0 := scale_quartic (eta w) (eta (w/2)) (eta (2*w))
    (F r:ℂ) hFC (eta_quad w hw)
  rw [haw,hdw] at h0
  change phase^24=b^16*(phase^2*(h:ℂ))^8+
    16*b^8*(phase^2*(h:ℂ))^16 at h0
  have hj3 : j^3=I := by
    calc j^3=phase^12 := by dsimp [j]; ring
         _=I := phase12
  have hj6 : j^6=-1 := by
    rw [show (6:ℕ)=3*2 by decide,pow_mul,hj3,Complex.I_sq]
  have hj9 : j^9=-I := by
    rw [show (9:ℕ)=6+3 by decide,pow_add,hj6,hj3]; ring
  have hjn : normSq j=1 := by dsimp [j]; rw [map_pow,phaseNorm,one_pow]
  have hj0 : j ≠ 0 := pow_ne_zero 4 hp0
  have hb8 : b^8=j*X := by dsimp [X]; field_simp [hj0]
  have hn : normSq X=(normSq b)^8 := by
    dsimp [X]; rw [Complex.normSq_div,map_pow,hjn,div_one]
  have hN : normSq X*h^8=1 := by
    rw [hn,← mul_pow,hbn,one_pow]
  have hNC : (normSq X:ℂ)*(h:ℂ)^8=1 := by exact_mod_cast hN
  have hX0 : X ≠ 0 := by
    intro hx
    rw [hx,map_zero,zero_mul] at hN
    norm_num at hN
  have hh0 : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (div_pos (AlgebraicReciprocity.H_pos hr) (AlgebraicReciprocity.F_pos hr)).ne'
  have h0' : (-1:ℂ)=(j*X)^2*(j^4*(h:ℂ)^8)+
      16*(j*X)*(j^8*(h:ℂ)^16) := by
    calc
      _=phase^24 := phase24.symm
      _=_ := h0
      _=_ := by rw [← hb8]; dsimp [j]; ring
  have h0r : (j*X)^2*(j^4*(h:ℂ)^8)+16*(j*X)*(j^8*(h:ℂ)^16)=
      -(X^2*(h:ℂ)^8+16*I*X*(h:ℂ)^16) := by
    calc
      _=j^6*X^2*(h:ℂ)^8+16*j^9*X*(h:ℂ)^16 := by ring
      _=_ := by rw [hj6,hj9]; ring
  rw [h0r] at h0'
  have he : X^2*(h:ℂ)^8+16*I*X*(h:ℂ)^16=1 := by
    linear_combination h0'
  have hbar : X+16*I*(h:ℂ)^8=conj X := by
    apply mul_left_cancel₀ (mul_ne_zero hX0 (pow_ne_zero 8 hh0))
    calc
      _=1 := by linear_combination he
      _=(normSq X:ℂ)*(h:ℂ)^8 := hNC.symm
      _=X*(h:ℂ)^8*conj X := by rw [← Complex.mul_conj]; ring
  have hbar' : X+I*((16*h^8:ℝ):ℂ)=conj X := by
    push_cast
    calc
      _=X+16*I*(h:ℂ)^8 := by ring
      _=_ := hbar
  have him := congrArg Complex.im hbar'
  simp only [Complex.add_im,Complex.mul_im,I_re,I_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,one_mul,zero_add,Complex.conj_im] at him
  change normSq X*X.im = -8
  linear_combination (normSq X/2)*him-8*hN

/-- The second child identity is obtained by eliminating the first child
from the eta triple and the eta quartic; it holds on the whole half-plane. -/
private lemma eta_child (z : ℂ) (hz : 0 < z.im) :
    let Z := eta ((z+1)/2)^8/(phase^8*eta (2*z)^8)
    (eta z/eta (2*z))^24=Z*(Z-16) := by
  let P := eta (z/2)^8
  let Q := eta ((z+1)/2)^8
  let R := eta (2*z)^8
  let Z := Q/(phase^8*R)
  have hzh : 0 < (z/2).im := by simpa only [Complex.div_ofNat_im] using half_pos hz
  have hz2 : 0 < (2*z).im := by
    norm_num [Complex.mul_im]
    positivity
  have hP : P ≠ 0 := pow_ne_zero _ (eta_ne _ hzh)
  have hR0 : eta (2*z) ≠ 0 := eta_ne _ hz2
  have hR : R ≠ 0 := pow_ne_zero _ hR0
  have hp : phase ≠ 0 := Complex.exp_ne_zero _
  have ht := congrArg (fun a : ℂ => a^8) (eta_triple z hz)
  simp only [mul_pow,← pow_mul] at ht
  norm_num at ht
  change Q*P*R=phase^8*eta z^24 at ht
  have hq := eta_quad z hz
  have hq' : eta z^24=P^2*R+16*P*R^2 := by
    dsimp [P,R]
    calc
      _=_ := hq
      _=_ := by ring
  have he : (P*R)*(Q-phase^8*(P+16*R))=0 := by
    linear_combination ht+phase^8*hq'
  have hQ : Q=phase^8*(P+16*R) :=
    sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero hP hR))
  have hZ : Z=P/R+16 := by
    dsimp only [Z]
    rw [hQ]
    field_simp [hp,hR] <;> ring
  change (eta z/eta (2*z))^24=Z*(Z-16)
  rw [hZ,show P/R+16-16=P/R by ring,div_pow,hq']
  have hR3 : eta (2*z)^24=R^3 := by dsimp [R]; ring
  rw [hR3]
  field_simp [hR] <;> ring

private lemma eta_child_poly (z : ℂ) (hz : 0 < z.im) :
    phase^16*eta z^24=eta ((z+1)/2)^8*
      (eta ((z+1)/2)^8-16*phase^8*eta (2*z)^8)*eta (2*z)^8 := by
  let P := eta (z/2)^8
  let Q := eta ((z+1)/2)^8
  let R := eta (2*z)^8
  have hzh : 0 < (z/2).im := by simpa only [Complex.div_ofNat_im] using half_pos hz
  have hz2 : 0 < (2*z).im := by
    norm_num [Complex.mul_im]
    positivity
  have hP : P ≠ 0 := pow_ne_zero _ (eta_ne _ hzh)
  have hR0 : eta (2*z) ≠ 0 := eta_ne _ hz2
  have hR : R ≠ 0 := pow_ne_zero _ hR0
  have hp : phase ≠ 0 := Complex.exp_ne_zero _
  have ht := congrArg (fun a : ℂ => a^8) (eta_triple z hz)
  simp only [mul_pow,← pow_mul] at ht
  norm_num at ht
  change Q*P*R=phase^8*eta z^24 at ht
  have hq := eta_quad z hz
  have hq' : eta z^24=P^2*R+16*P*R^2 := by
    dsimp [P,R]
    calc
      _=_ := hq
      _=_ := by ring
  have he : (P*R)*(Q-phase^8*(P+16*R))=0 := by
    linear_combination ht+phase^8*hq'
  have hQ : Q=phase^8*(P+16*R) :=
    sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero hP hR))
  change phase^16*eta z^24=Q*(Q-16*phase^8*R)*R
  rw [hq',hQ]
  ring


set_option maxHeartbeats 6000000

private lemma cycle47 (x : ℝ) (hx0 : 0<x) (hlo : 1/256<x^8)
    (hhi : x^8<1/16) (hx : x=Real.sqrt 2*H (Real.sqrt 47)/F (Real.sqrt 47)) :
    x^5+2*x^4+2*x^3+x^2-1=0 := by
  let r := Real.sqrt 47
  let w := AlgebraicReciprocity.tau r
  let z : ℂ := (w-5)/4
  let h : ℝ := H r/F r
  let b : ℂ := eta (w/2)/(F r:ℂ)
  let c : ℂ := eta (w/4)/(F r:ℂ)
  let e : ℂ := eta ((w/4+1)/2)/(F r:ℂ)
  let j : ℂ := phase^4
  let X := V r
  let U : ℂ := c^8/j^2
  let ξ : ℂ := -Complex.I*X
  let K : ℂ := z^4
  let s := x^8
  let S : ℂ := s
  let a : ℂ := S*ξ
  let k : ℂ := 512*K
  have hr : 0<r := Real.sqrt_pos.2 (by norm_num)
  have hr2 : r^2=47 := Real.sq_sqrt (by norm_num)
  have hrC : (r:ℂ)^2=47 := by exact_mod_cast hr2
  have hF : F r≠0 := (AlgebraicReciprocity.F_pos hr).ne'
  have hFC : (F r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hF
  have hw : 0<w.im := tau_pos r hr
  have hw2 : 0<(w/2).im := by simpa only [Complex.div_ofNat_im] using half_pos hw
  have hw4 : 0<(w/4).im := by
    rw [show w/4=w/2/2 by ring]
    simpa only [Complex.div_ofNat_im] using half_pos hw2
  have hz : 0<z.im := by
    change 0<((w-5)/4).im
    norm_num [Complex.div_natCast_im,Complex.sub_im]
    positivity
  have hz0 : z≠0 := by intro he; rw [he,Complex.zero_im] at hz; exact (lt_irrefl _ hz)
  have hp0 : phase≠0 := Complex.exp_ne_zero _
  have hj0 : j≠0 := pow_ne_zero 4 hp0
  have hj3 : j^3=Complex.I := by
    calc
      _=phase^12 := by dsimp [j]; ring
      _=_ := phase12
  have hj6 : j^6= -1 := by
    calc
      _=(j^3)^2 := by ring
      _=_ := by rw [hj3,Complex.I_sq]
  have hp8 : phase^8=j^2 := by dsimp [j]; ring
  have hp16 : phase^16=j^4 := by dsimp [j]; ring
  have hjn : normSq j=1 := by dsimp [j]; rw [map_pow,phaseNorm,one_pow]
  have hjcn : conj (j^2)*j^2=1 := by
    rw [mul_comm,Complex.mul_conj,map_pow,hjn,one_pow,Complex.ofReal_one]
  have hb8 : b^8=j*X := by
    change b^8=j*(b^8/j)
    field_simp [hj0]
  have hc8 : c^8=j^2*U := by dsimp only [U]; field_simp [hj0]
  have hXξ : X=Complex.I*ξ := by
    dsimp only [ξ]
    calc
      _= (-(Complex.I*Complex.I))*X := by rw [Complex.I_mul_I]; ring
      _=_ := by ring
  have hb8' : b^8=j^4*ξ := by
    rw [hb8,hXξ,← hj3]
    ring
  have hnormB := (half_data r hr).1
  have hbn : normSq b*h=1 := by
    dsimp [b,h]
    rw [Complex.normSq_div,Complex.normSq_ofReal]
    field_simp [hF]
    linear_combination hnormB
  have hXnorm : normSq X=(normSq b)^8 := by
    change normSq (b^8/j)=(normSq b)^8
    rw [Complex.normSq_div,map_pow,hjn,div_one]
  have hN : normSq X*h^8=1 := by rw [hXnorm,← mul_pow,hbn,one_pow]
  have hs8 : s=16*h^8 := by
    have htwo : (Real.sqrt 2)^8=16 := by
      rw [show (8:ℕ)=2*4 by decide,pow_mul,Real.sq_sqrt (by norm_num)]
      norm_num
    have hx' : x=Real.sqrt 2*h := by dsimp [h,r]; rw [hx]; ring
    dsimp only [s]
    rw [hx',mul_pow,htwo]
  have hst : s*normSq X=16 := by
    rw [hs8]
    linear_combination 16*hN
  have ht0 : normSq X≠0 := by
    intro hh
    rw [hh,mul_zero] at hst
    norm_num at hst
  have hi := (half_data r hr).2
  change normSq X*X.im= -8 at hi
  have hXim : X.im= -s/2 := by
    have he : normSq X*(X.im+s/2)=0 := by linear_combination hi+hst/2
    have he' := (mul_eq_zero.mp he).resolve_left ht0
    linarith only [he']
  have hatr : a+conj a= -S^2 := by
    apply Complex.ext <;> dsimp only [a,ξ,S] <;>
      norm_num [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
        Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im,
        hXim,pow_two] <;> ring
  have han : a*conj a=16*S := by
    have hn : normSq a=s^2*normSq X := by
      dsimp only [a,ξ,S]
      simp only [map_mul,Complex.normSq_ofReal,Complex.normSq_neg,Complex.normSq_I,one_mul]
      ring
    have hn' : s^2*normSq X=16*s := by linear_combination s*hst
    rw [Complex.mul_conj,hn,hn']
    dsimp only [S]
    push_cast <;> ring
  have haw : eta w=phase*(F r:ℂ) := eta_tau r hr
  have haw' : eta w/(F r:ℂ)=phase := by rw [haw]; field_simp [hFC]
  have h1' := eta_quad (w/2) hw2
  rw [show w/2/2=w/4 by ring,show 2*(w/2)=w by ring] at h1'
  have h1 := scale_quartic (eta (w/2)) (eta (w/4)) (eta w) (F r:ℂ) hFC h1'
  rw [haw'] at h1
  change b^24=c^16*phase^8+16*c^8*phase^16 at h1
  have hquad : U^2+16*U+ξ^3=0 := by
    have hI3 : (-Complex.I:ℂ)^3=Complex.I := by
      calc
        _= -(Complex.I^2)*Complex.I := by ring
        _=_ := by rw [Complex.I_sq]; ring
    have hξ3 : ξ^3=Complex.I*X^3 := by dsimp only [ξ]; rw [mul_pow,hI3]
    have hh : Complex.I*X^3= -(U^2+16*U) := by
      calc
        _=(j*X)^3 := by rw [mul_pow,hj3]
        _=b^24 := by rw [← hb8]; ring
        _=c^16*phase^8+16*c^8*phase^16 := h1
        _=(c^8)^2*j^2+16*c^8*j^4 := by rw [hp8,hp16]; ring
        _=j^6*(U^2+16*U) := by rw [hc8]; ring
        _=_ := by rw [hj6]; ring
    linear_combination hh+hξ3
  have hwprod : w*(w-1)= -12 := by
    dsimp [w,AlgebraicReciprocity.tau]
    calc
      _=(((r:ℂ)^2)*Complex.I^2-1)/4 := by ring
      _=_ := by rw [hrC,Complex.I_sq]; norm_num
  have h32 : (w+4)*(w-5)= -32 := by linear_combination hwprod
  have hinv : -1/z=(w/4+1)/2 := by
    apply (div_eq_iff hz0).2
    calc
      _=(w+4)*(w-5)/32 := by rw [h32]; norm_num
      _=_ := by dsimp [z]; ring
  have hzconj : z= -conj (w/4)-1 := by
    apply Complex.ext <;> dsimp [z,w,AlgebraicReciprocity.tau] <;>
      norm_num [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
        Complex.mul_re,Complex.mul_im,Complex.div_natCast_re,Complex.div_natCast_im,
        Complex.conj_re,Complex.conj_im] <;> ring
  have hT : conj (eta (w/4))=phase^2*eta z := by
    have hh := EtaProductPhase.etaProduct_T z
    rw [show z+1= -conj (w/4) by rw [hzconj]; ring,eta_conj,← phase2] at hh
    exact hh
  have hS := etaS39 z hz
  rw [hinv] at hS
  have heform : phase^2*e=EtaSPhase.sFactor z*conj c := by
    dsimp only [e,c]
    rw [hS,map_div₀,conj_ofReal,hT]
    ring
  have he8 : phase^16*e^8=K*conj (c^8) := by
    calc
      _=(phase^2*e)^8 := by ring
      _=(EtaSPhase.sFactor z*conj c)^8 := by rw [heform]
      _=_ := by rw [mul_pow,sf8,map_pow] <;> rfl
  have he8' : e^8= -K*conj U := by
    have hh : j^4*e^8=K*(conj (j^2)*conj U) := by
      rw [← hp16,he8,hc8,map_mul]
    have hh' : -e^8=K*conj U := by
      calc
        _=(-1:ℂ)*e^8 := by ring
        _=j^2*(j^4*e^8) := by rw [← hj6]; ring
        _=K*conj U*(conj (j^2)*j^2) := by rw [hh]; ring
        _=_ := by rw [hjcn,mul_one]
    linear_combination -hh'
  have hbraw : eta (w/2)=b*(F r:ℂ) := by dsimp [b]; field_simp [hFC]
  have hcraw : eta (w/4)=c*(F r:ℂ) := by dsimp [c]; field_simp [hFC]
  have heraw : eta ((w/4+1)/2)=e*(F r:ℂ) := by dsimp [e]; field_simp [hFC]
  have hraw := eta_child_poly (w/4) hw4
  rw [show 2*(w/4)=w/2 by ring,hbraw,hcraw,heraw] at hraw
  have hcy : phase^16*c^24=e^8*(e^8-16*phase^8*b^8)*b^8 := by
    apply mul_right_cancel₀ (pow_ne_zero 24 hFC)
    linear_combination hraw
  have hcy' : j^4*(j^2*U)^3=
      (-K*conj U)*(-K*conj U-16*j^2*(j^4*ξ))*(j^4*ξ) := by
    calc
      _=phase^16*c^24 := by rw [← hc8,← hp16]; ring
      _=_ := hcy
      _=_ := by rw [he8',hp8,hb8']
  have hcyc : U^3= -K^2*ξ*(conj U)^2+16*K*ξ^2*conj U := by
    apply mul_left_cancel₀ (pow_ne_zero 4 hj0)
    calc
      _= -(j^4*(j^2*U)^3) := by
        calc
          _= -(j^4*j^6*U^3) := by rw [hj6]; ring
          _=_ := by ring
      _= -((-K*conj U)*(-K*conj U-16*j^2*(j^4*ξ))*(j^4*ξ)) := by rw [hcy']
      _=_ := by
        linear_combination (-(16:ℂ)*K*conj U*j^4*ξ^2)*hj6
  have hzexpr : z=(-9+(r:ℂ)*Complex.I)/8 := by
    dsimp [z,w,AlgebraicReciprocity.tau]
    ring
  have hz2 : z^2=(17-9*(r:ℂ)*Complex.I)/32 := by
    rw [hzexpr]
    calc
      _=(81-18*(r:ℂ)*Complex.I+(r:ℂ)^2*Complex.I^2)/64 := by ring
      _=_ := by rw [hrC,Complex.I_sq]; ring
  have hz4 : z^4=(-1759-153*(r:ℂ)*Complex.I)/512 := by
    calc
      _=(z^2)^2 := by ring
      _=((17-9*(r:ℂ)*Complex.I)/32)^2 := by rw [hz2]
      _=(289-306*(r:ℂ)*Complex.I+81*(r:ℂ)^2*Complex.I^2)/1024 := by ring
      _=_ := by rw [hrC,Complex.I_sq]; ring
  have hkform : k= -1759-153*(r:ℂ)*Complex.I := by
    dsimp only [k,K]
    rw [hz4]
    ring
  have hkc : conj k= -1759+153*(r:ℂ)*Complex.I := by
    rw [hkform]
    simp only [map_sub,map_neg,map_mul,map_ofNat,conj_ofReal,conj_I]
    ring
  have hktr : k+conj k= -3518 := by
    calc
      _=(-1759-153*(r:ℂ)*Complex.I)+(-1759+153*(r:ℂ)*Complex.I) := by rw [hkc,hkform]
      _=_ := by ring
  have hkn : k*conj k=4194304 := by
    calc
      _=(-1759-153*(r:ℂ)*Complex.I)*(-1759+153*(r:ℂ)*Complex.I) := by rw [hkc,hkform]
      _=(1759:ℂ)^2-153^2*(r:ℂ)^2*Complex.I^2 := by ring
      _=_ := by rw [hrC,Complex.I_sq]; norm_num
  have hu : S^3*(U^2+16*U)+a^3=0 := by
    dsimp only [a]
    linear_combination S^3*hquad
  have hv : S^3*((conj U)^2+16*conj U)+(conj a)^3=0 := by
    have hh := congrArg (fun z : ℂ => conj z) hu
    simpa only [S,map_pow,map_mul,map_add,map_ofNat,map_zero,conj_ofReal] using hh
  have hc' : 262144*S^3*U^3= -k^2*a*S^2*(conj U)^2+8192*k*a^2*S*conj U := by
    dsimp only [a,k]
    linear_combination 262144*S^3*hcyc
  have hc'' : 262144*S^3*(conj U)^3=
      -(conj k)^2*conj a*S^2*U^2+8192*conj k*(conj a)^2*S*U := by
    have hh := congrArg (fun z : ℂ => conj z) hc'
    simpa [S,map_mul,map_pow,map_add,map_neg,map_ofNat,conj_ofReal] using hh
  exact ClassInvariant47Algebra.finish x s a (conj a) k (conj k) U (conj U)
    hx0 rfl hlo hhi hatr han hktr hkn hu hv hc' hc''

/-- Uniform lower bound for the alternating Euler product. -/
private lemma small_product_lower (q : ℝ) (hq0 : 0<q) (hq1 : q<1/100) :
    (98/99:ℝ) ≤ qPochR q (-q) := by
  have hq : q<1 := by linarith
  have hqabs : |-q|<1 := by simpa only [abs_neg,abs_of_pos hq0] using hq
  have hden : 0<1-q := sub_pos.mpr hq
  let S : ℕ → ℝ := fun n => q/(1-q)*(1-q^n)
  have hterm (n : ℕ) : q*(-q)^n ≤ q^(n+1) := by
    calc
      _ ≤ |q*(-q)^n| := le_abs_self _
      _ = _ := by rw [abs_mul,abs_pow,abs_neg,abs_of_pos hq0,pow_succ] <;> ring
  have hfac (n : ℕ) : 0≤1-q*(-q)^n := by
    have hp : q^(n+1) ≤ 1 := pow_le_one₀ hq0.le hq.le
    linarith only [hterm n,hp]
  have hprod (N : ℕ) : 0≤ ∏ n ∈ Finset.range N, (1-q*(-q)^n) := by
    exact Finset.prod_nonneg (fun n hn => hfac n)
  have hs0 (n : ℕ) : 0≤S n := by
    dsimp only [S]
    exact mul_nonneg (div_nonneg hq0.le hden.le)
      (sub_nonneg.mpr (pow_le_one₀ hq0.le hq.le))
  have hstep (n : ℕ) : S (n+1)=S n+q^(n+1) := by
    dsimp only [S]
    rw [pow_succ]
    field_simp [hden.ne'] <;> ring
  have hfin (N : ℕ) : 1-S N ≤ ∏ n ∈ Finset.range N, (1-q*(-q)^n) := by
    induction N with
    | zero => simp [S]
    | succ n ih =>
      rw [hstep,Finset.prod_range_succ]
      have hn : 0≤1-q^(n+1) :=
        sub_nonneg.mpr (pow_le_one₀ hq0.le hq.le)
      calc
        _ ≤ (1-S n)*(1-q^(n+1)) := by
          nlinarith only [mul_nonneg (hs0 n) (pow_nonneg hq0.le (n+1))]
        _ ≤ (∏ i ∈ Finset.range n, (1-q*(-q)^i))*(1-q^(n+1)) :=
          mul_le_mul_of_nonneg_right ih hn
        _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left (hterm n) 1) (hprod n)
  have hSle (N : ℕ) : S N ≤ 1/99 := by
    have hh : q/(1-q)≤1/99 := (div_le_iff₀ hden).2 (by linarith)
    exact (mul_le_of_le_one_right (div_nonneg hq0.le hden.le)
      (by linarith only [pow_nonneg hq0.le N] : 1-q^N≤1)).trans hh
  have ht : Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, (1-q*(-q)^n))
      atTop (𝓝 (qPochR q (-q))) :=
    (qPochR_multipliable q (-q) hqabs).hasProd.tendsto_prod_nat
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds ht
  intro N
  exact (by linarith only [hSle N] : (98/99:ℝ)≤1-S N).trans (hfin N)

private lemma r47_gt6 : 6<Real.sqrt 47 := by
  have hr0 := Real.sqrt_nonneg 47
  have hr2 : (Real.sqrt 47)^2=47 := Real.sq_sqrt (by norm_num)
  by_contra! hn
  have h := pow_le_pow_left₀ hr0 hn 2
  nlinarith only [h,hr2]

private lemma r47_lt7 : Real.sqrt 47<7 := by
  have hr2 : (Real.sqrt 47)^2=47 := Real.sq_sqrt (by norm_num)
  by_contra! hn
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤7) hn 2
  nlinarith only [h,hr2]

private lemma exp_bound47 : 256<Real.exp (Real.pi*Real.sqrt 47/3) := by
  have hpi := Real.pi_gt_three
  have hr := r47_gt6
  have h := mul_pos (sub_pos.mpr hpi) (sub_pos.mpr hr)
  have harg : (6:ℝ)<Real.pi*Real.sqrt 47/3 := by nlinarith only [h,hpi,hr]
  have he : (256:ℝ)<Real.exp 6 := by
    have h := Real.sum_le_exp_of_nonneg (x:=(6:ℝ)) (by norm_num) 8
    have hh : (256:ℝ)<∑ i ∈ Finset.range 8, (6:ℝ)^i/i.factorial := by
      norm_num [Finset.sum_range_succ,Nat.factorial_succ]
    exact hh.trans_le h
  exact he.trans (Real.exp_lt_exp.mpr harg)

private lemma nome_bound47 : qN (Real.sqrt 47)<1/100 := by
  have hpi := Real.pi_gt_three
  have hr := r47_gt6
  have h := mul_pos (sub_pos.mpr hpi) (sub_pos.mpr hr)
  have harg : (18:ℝ)<Real.pi*Real.sqrt 47 := by nlinarith only [h,hpi,hr]
  have he : (100:ℝ)<Real.exp 18 := by
    have h := Real.sum_le_exp_of_nonneg (x:=(18:ℝ)) (by norm_num) 3
    have hh : (100:ℝ)<∑ i ∈ Finset.range 3, (18:ℝ)^i/i.factorial := by
      norm_num [Finset.sum_range_succ,Nat.factorial_succ]
    exact hh.trans_le h
  have hbig := he.trans (Real.exp_lt_exp.mpr harg)
  unfold AlgebraicReciprocity.q
  rw [show -Real.pi*Real.sqrt 47= -(Real.pi*Real.sqrt 47) by ring,Real.exp_neg,← one_div]
  apply (div_lt_iff₀ (Real.exp_pos _)).2
  linarith only [hbig]

private lemma exp_lower47 : (73/200:ℝ)<Real.exp (-Real.pi*Real.sqrt 47/24) := by
  have hr : 0<Real.sqrt 47 := Real.sqrt_pos.2 (by norm_num)
  have hpi : Real.pi<(63/20:ℝ) := by linarith only [Real.pi_lt_d2]
  have h1 := mul_lt_mul_of_pos_right hpi hr
  have h2 := mul_lt_mul_of_pos_left r47_lt7 (by norm_num : (0:ℝ)<63/20)
  have harg : (-1:ℝ)< -Real.pi*Real.sqrt 47/24 := by linarith only [h1,h2]
  have he : (73/200:ℝ)<Real.exp (-1) := by linarith only [Real.exp_neg_one_gt_d9]
  exact he.trans (Real.exp_lt_exp.mpr harg)

/-- The exact product at the nome exp(-pi sqrt(47)). -/
theorem value47 :
    let r := Real.sqrt 47
    let q := qN r
    let x := Real.sqrt 2*Real.exp (-Real.pi*r/24)*
      (qPochhammerInfinity (q:ℂ) (-(q:ℂ))).re
    x^5+2*x^4+2*x^3+x^2-1=0 := by
  let r := Real.sqrt 47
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
        have h := exp_bound47
        change 256 < Real.exp (Real.pi*r/3) at h
        linarith
  have hPlo : (98/99:ℝ)≤qPochR q (-q) :=
    small_product_lower q hq.1 (by change qN (Real.sqrt 47)<1/100; exact nome_bound47)
  have hsqrt : (7/5:ℝ)<Real.sqrt 2 := by
    have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
    by_contra! hn
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hn 2
    nlinarith only [h,hs]
  have he : (73/200:ℝ)<Real.exp (-Real.pi*r/24) := exp_lower47
  have hxlower : (1/2:ℝ)<x := by
    dsimp only [x]
    rw [← hc]
    calc
      _ < (7/5:ℝ)*(73/200)*(98/99) := by norm_num
      _ ≤ (Real.sqrt 2*Real.exp (-Real.pi*r/24))*qPochR q (-q) :=
        mul_le_mul (mul_le_mul hsqrt.le he.le (by norm_num) (Real.sqrt_nonneg _))
          hPlo (by norm_num) (by positivity)
  have hx8lo : (1/256:ℝ)<x^8 := by
    have hh := pow_lt_pow_left₀ hxlower (by norm_num : (0:ℝ)≤1/2) (n:=8) (by decide)
    norm_num at hh
    exact hh
  change x^5+2*x^4+2*x^3+x^2-1=0
  exact cycle47 x hx0 hx8lo hslt hx

end RNotes.PartI.Chapter05.ClassInvariant47Proof


