-- Prove2me | Definitions.hex_65.hex_1c.Def_RNotes_PartI_Chapter05_ClassInvariant39Proof
-- name    : RNotes_PartI_Chapter05_ClassInvariant39Proof
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:17:22.181422+00:00
-- url     : https://prove2.me/theorems/651c73d5-ffb5-5186-847a-6a4f251f6bcf
-- title:
--   Lost Notebook formalization support module PartI.Chapter05.ClassInvariant39Proof
-- statement:
--   Support module `RNotes.PartI.Chapter05.ClassInvariant39Proof` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 46 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter05.ClassInvariant39Proof of the rnote repository at 70aab5fc.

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
Degree-two eta identities for the discriminant -39 cycle.
The preliminary lemmas are copied from ClassInvariant31Proof at the pinned commit.
-/
namespace RNotes.PartI.Chapter05.ClassInvariant39Proof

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

/-- Pure real elimination. No approximations are used in selecting the
root: the other factor of the cubic is positive for Z >= 2. -/
private lemma finish39 (y d l m W t x i : ℝ)
    (hy : 0 < y) (hd : d^2=13) (hd0 : 0 < d)
    (hl : l=(7+15*d)/64)
    (hm : 1024*m^2=(561-105*d)/2)
    (hunit : l^2+m^2=1)
    (hW : W=y^4) (ht : t=x^2+i^2) (hi : t*i= -8)
    (hlin : W^3*m*(t*x)=8-8*l*W^3)
    (hcycle : W^4*t^3=65536-2048*(15*d-7)*W+65536*W^2) :
    y^4-y^3-y^2-y+1=0 := by
  have hW0 : 0 < W := by rw [hW]; positivity
  have hisq := congrArg (fun a : ℝ => a^2) hi
  have ht3 : t^3=(t*x)^2+64 := by
    linear_combination t^2*ht+hisq
  have hs := congrArg (fun a : ℝ => a^2) hlin
  have hp : m^2*W^6*t^3=64*(1-2*l*W^3+W^6) := by
    linear_combination m^2*W^6*ht3+hs+64*W^6*hunit
  have hpoly : W^6-(1024*m^2)*(W^4+W^2)+
      (32*m^2*(15*d-7)-2*l)*W^3+1=0 := by
    linear_combination (m^2*W^2/64)*hcycle-hp/64
  have hcoef : 32*m^2*(15*d-7)-2*l=(285*d-763)/2 := by
    linear_combination ((15*d-7)/32)*hm-2*hl-(1575/64)*hd
  rw [hm,hcoef] at hpoly
  let Z : ℝ := W+1/W
  have hZw : W*Z=W^2+1 := by dsimp [Z]; field_simp [hW0.ne'] <;> ring
  have hZmul : W^3*(Z^3-((567-105*d)/2)*Z+(285*d-763)/2)=0 := by
    calc
      _=(W*Z)^3-((567-105*d)/2)*W^2*(W*Z)+
          ((285*d-763)/2)*W^3 := by ring
      _=_ := by rw [hZw]; linear_combination hpoly
  have hZ := (mul_eq_zero.mp hZmul).resolve_left (pow_ne_zero 3 hW0.ne')
  have hZge : 2 ≤ Z := by
    by_contra! hn
    have hh : W*Z < W*2 := mul_lt_mul_of_pos_left hn hW0
    rw [hZw] at hh
    nlinarith only [hh,sq_nonneg (W-1)]
  have hf : (Z-(7+3*d)/2)*(Z^2+((7+3*d)/2)*Z-242+63*d)=0 := by
    linear_combination hZ-(9*Z/4+189/2)*hd
  have hdl : (18/5:ℝ) < d := by
    by_contra! hn
    have h := pow_le_pow_left₀ hd0.le hn 2
    nlinarith only [h,hd]
  have hzsq : 4 ≤ Z^2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hZge 2
    norm_num at h
    exact h
  have hzlin : (7+3*d)/2*2 ≤ (7+3*d)/2*Z :=
    mul_le_mul_of_nonneg_left hZge (by positivity)
  have hpos : 0 < Z^2+((7+3*d)/2)*Z-242+63*d := by
    linarith only [hzsq,hzlin,hdl]
  have hZval : Z=(7+3*d)/2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hpos.ne')
  let u : ℝ := y+1/y
  let v : ℝ := (1+d)/2
  have huy : y*u=y^2+1 := by dsimp [u]; field_simp [hy.ne'] <;> ring
  have huge : 2 ≤ u := by
    by_contra! hn
    have hh : y*u < y*2 := mul_lt_mul_of_pos_left hn hy
    rw [huy] at hh
    nlinarith only [hh,sq_nonneg (y-1)]
  have hvge : 2 ≤ v := by dsimp [v]; linarith only [hdl]
  have hv2 : v^2=v+3 := by dsimp [v]; linear_combination hd/4
  have hv4 : v^4-4*v^2+2=(7+3*d)/2 := by
    calc
      _=(v^2)^2-4*v^2+2 := by ring
      _=(v+3)^2-4*(v+3)+2 := by rw [hv2]
      _=v^2+2*v-1 := by ring
      _=3*v+2 := by rw [hv2]; ring
      _=_ := by dsimp [v]; ring
  have hzuy : y^4*Z=y^8+1 := by
    calc
      _=W*Z := by rw [hW]
      _=W^2+1 := hZw
      _=_ := by rw [hW]; ring
  have hzu : Z=u^4-4*u^2+2 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 hy.ne')
    calc
      _=y^8+1 := hzuy
      _=(y*u)^4-4*y^2*(y*u)^2+2*y^4 := by rw [huy]; ring
      _=_ := by ring
  have huv0 : (u-v)*((u+v)*(u^2+v^2-4))=0 := by
    linear_combination -hzu+hZval-hv4
  have huvpos : 0 < (u+v)*(u^2+v^2-4) := by
    have hu2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) huge 2
    have hv2' := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hvge 2
    norm_num at hu2 hv2'
    exact mul_pos (by linarith only [huge,hvge]) (by linarith only [hu2,hv2'])
  have huv : u=v := sub_eq_zero.mp ((mul_eq_zero.mp huv0).resolve_right huvpos.ne')
  have hu2 : u^2-u-3=0 := by rw [huv,hv2]; ring
  calc
    _=(y*u)^2-y*(y*u)-3*y^2 := by rw [huy]; ring
    _=y^2*(u^2-u-3) := by ring
    _=0 := by rw [hu2,mul_zero]

/-- The CM cycle at the two half-line points with parameters a and 3a. -/
private lemma cycle39 (a : ℝ) (ha : 0 < a) (ha2 : a^2=13/3) :
    let y := (F a/H a)/(F (3*a)/H (3*a))
    y^4-y^3-y^2-y+1=0 := by
  let w := AlgebraicReciprocity.tau (3*a)
  let v := AlgebraicReciprocity.tau a
  let A := F (3*a)
  let D := F a
  let b := eta (w/2)
  let c := eta (v/2)
  let y := (F a/H a)/(F (3*a)/H (3*a))
  let W := y^4
  let X := V (3*a)
  let Y := V a
  let t := normSq X
  let d := Real.sqrt 3*a
  let l := (7+15*d)/64
  let m := (15*a-7*Real.sqrt 3)/64
  let L : ℂ := phase^16*v^4*(9/16)
  let J : ℂ := -9*conj (phase^16)*v^4
  let Z : ℂ := eta ((w/2+1)/2)^8/(phase^8*eta w^8)
  have ha3 : 0 < 3*a := by positivity
  have hA : 0 < A := AlgebraicReciprocity.F_pos ha3
  have hD : 0 < D := AlgebraicReciprocity.F_pos ha
  have hAC : (A:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
  have hDC : (D:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
  have hH3 := AlgebraicReciprocity.H_pos ha3
  have hH1 := AlgebraicReciprocity.H_pos ha
  have hy : 0 < y := div_pos (div_pos hD hH1) (div_pos hA hH3)
  have hp : phase ≠ 0 := Complex.exp_ne_zero _
  have hw : 0 < w.im := tau_pos (3*a) ha3
  have hv : 0 < v.im := tau_pos a ha
  have hw2 : 0 < (w/2).im := by simpa only [Complex.div_ofNat_im] using half_pos hw
  have hv2 : 0 < (v/2).im := by simpa only [Complex.div_ofNat_im] using half_pos hv
  have hv0 : v ≠ 0 := by intro h; rw [h,Complex.zero_im] at hv; exact (lt_irrefl _ hv)
  have hv20 : v/2 ≠ 0 := div_ne_zero hv0 (by norm_num)
  have haC : (a:ℂ)^2=13/3 := by
    calc
      (a:ℂ)^2 = ((a^2:ℝ):ℂ) := (Complex.ofReal_pow a 2).symm
      _ = ((13/3:ℝ):ℂ) := congrArg (fun x : ℝ => (x:ℂ)) ha2
      _ = 13/3 := by push_cast <;> norm_num
  have hwv : w=3*v-1 := by
    dsimp [w,v,AlgebraicReciprocity.tau]
    push_cast
    ring
  have hvprod : v*(v-1)=-(4/3) := by
    dsimp [v,AlgebraicReciprocity.tau]
    calc
      _=(((a:ℂ)^2)*Complex.I^2-1)/4 := by ring
      _=_ := by rw [haC,Complex.I_sq] <;> norm_num
  have hinv : -1/(v/2)=w/2-1 := by
    apply (div_eq_iff hv20).2
    rw [hwv]
    calc
      _=(3/4:ℂ)*(v*(v-1)) := by rw [hvprod]; norm_num
      _=_ := by ring
  have hinv' : -1/v+1=(w/2+1)/2 := by
    have hh : -1/v=(3/4:ℂ)*(v-1) := by
      apply (div_eq_iff hv0).2
      calc
        _=(3/4:ℂ)*(v*(v-1)) := by rw [hvprod]; norm_num
        _=_ := by ring
    rw [hh,hwv]
    ring
  have hbS : b=phase^2*(EtaSPhase.sFactor (v/2)*c) := by
    have hs := etaS39 (v/2) hv2
    rw [hinv] at hs
    have ht := EtaProductPhase.etaProduct_T (w/2-1)
    rw [show w/2-1+1=w/2 by ring,← phase2,hs] at ht
    exact ht
  have hb8 : b^8=phase^16*(v^4/16)*c^8 := by
    calc
      _=(phase^2)^8*(EtaSPhase.sFactor (v/2))^8*c^8 := by rw [hbS]; ring
      _=_ := by rw [sf8]; ring
  have hvnorm : normSq v=4/3 := by
    dsimp [v,AlgebraicReciprocity.tau]
    norm_num [Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.div_natCast_re,Complex.div_natCast_im]
    nlinarith only [ha2]
  have hvhalfn : normSq (v/2)=1/3 := by
    rw [Complex.normSq_div,hvnorm]
    norm_num [Complex.normSq_apply]
  have hsf : normSq (EtaSPhase.sFactor (v/2))^2=1/3 := by
    rw [← map_pow,EtaSPhase.sFactor_sq,map_mul,Complex.normSq_neg,
      Complex.normSq_I,one_mul,hvhalfn]
  have hbc : normSq c^2=3*normSq b^2 := by
    have hn := congrArg (fun z : ℂ => normSq z^2) hbS
    simp only [map_mul,map_pow,phaseNorm,one_pow,one_mul,mul_pow,hsf] at hn
    linear_combination -3*hn
  have hbn : normSq b*H (3*a)=A^3 := (half_data (3*a) ha3).1
  have hcn : normSq c*H a=D^3 := (half_data a ha).1
  have hb0 : b ≠ 0 := eta_ne _ hw2
  have hbn0 : normSq b ≠ 0 := fun h => hb0 (Complex.normSq_eq_zero.mp h)
  have hR1 : F a/H a=normSq c/D^2 := by
    apply (div_eq_div_iff hH1.ne' (pow_ne_zero 2 hD.ne')).2
    change D*D^2=normSq c*H a
    rw [hcn]; ring
  have hR3 : F (3*a)/H (3*a)=normSq b/A^2 := by
    apply (div_eq_div_iff hH3.ne' (pow_ne_zero 2 hA.ne')).2
    change A*A^2=normSq b*H (3*a)
    rw [hbn]; ring
  have hyrel : y*D^2*normSq b=normSq c*A^2 := by
    dsimp only [y]
    rw [hR1,hR3]
    field_simp [hA.ne',hD.ne',hbn0] <;> ring
  have hy2mul : (y^2*D^4-3*A^4)*(normSq b)^2=0 := by
    have hh := congrArg (fun z : ℝ => z^2) hyrel
    linear_combination hh+A^4*hbc
  have hy2 : y^2*D^4=3*A^4 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hy2mul).resolve_right (pow_ne_zero 2 hbn0))
  have hWrel : W*D^8=9*A^8 := by
    dsimp only [W]
    have hh := congrArg (fun z : ℝ => z^2) hy2
    linear_combination hh
  have hWC : (W:ℂ)*(D:ℂ)^8=9*(A:ℂ)^8 := by exact_mod_cast hWrel
  have hX : X*(phase^4*(A:ℂ)^8)=b^8 := V_form (3*a) ha3
  have hY : Y*(phase^4*(D:ℂ)^8)=c^8 := V_form a ha
  have hLrel : (W:ℂ)*X=L*Y := by
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 4 hp) (pow_ne_zero 8 hAC))
    calc
      _=(W:ℂ)*b^8 := by rw [mul_assoc,hX]
      _=phase^16*(v^4/16)*((W:ℂ)*c^8) := by rw [hb8]; ring
      _=phase^16*(v^4/16)*Y*phase^4*((W:ℂ)*(D:ℂ)^8) := by rw [← hY]; ring
      _=_ := by rw [hWC]; dsimp only [L]; ring
  have hv4 : v^4=(-7/18:ℂ)-(5/6:ℂ)*(a:ℂ)*I := by
    have hv2' : v^2=((-5/6:ℂ)+(a:ℂ)*I/2) := by
      dsimp [v,AlgebraicReciprocity.tau]
      calc
        _=(1+2*(a:ℂ)*Complex.I+(a:ℂ)^2*Complex.I^2)/4 := by ring
        _=_ := by rw [haC,Complex.I_sq] <;> ring
    calc
      v^4=(v^2)^2 := by ring
      _=((-5/6:ℂ)+(a:ℂ)*Complex.I/2)^2 := by rw [hv2']
      _=(25/36:ℂ)-(5/6:ℂ)*(a:ℂ)*Complex.I+(a:ℂ)^2*Complex.I^2/4 := by ring
      _=_ := by rw [haC,Complex.I_sq] <;> ring
  have hLexp : L=(l:ℂ)+(m:ℂ)*I := by
    dsimp only [L,l,m,d]
    rw [phase16,hv4]
    apply Complex.ext <;>
      norm_num [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
        Complex.sub_re,Complex.sub_im,Complex.div_natCast_re,
        Complex.div_natCast_im,Complex.neg_re,Complex.neg_im] <;> ring
  have hk2 : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  have hd0 : 0 < d := by dsimp [d]; positivity
  have hd2 : d^2=13 := by dsimp [d]; rw [mul_pow,hk2,ha2]; norm_num
  have hm2 : 1024*m^2=(561-105*d)/2 := by
    dsimp only [m,d]
    linear_combination (225/4)*ha2+(49/4)*hk2
  have hdk : d=Real.sqrt 3*a := rfl
  have hunit : l^2+m^2=1 := by
    dsimp only [l,m]
    linear_combination (225/4096)*hd2+(225/4096)*ha2+
      (49/4096)*hk2+(210/4096)*hdk
  have hLn : normSq L=1 := by
    rw [hLexp]
    simpa [Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,pow_two] using hunit
  have hLc : conj L*L=1 := by rw [mul_comm,Complex.mul_conj,hLn,Complex.ofReal_one]
  have htY : normSq Y=W^2*t := by
    have hh := congrArg normSq hLrel
    simp only [map_mul,Complex.normSq_ofReal,hLn,one_mul] at hh
    simpa only [pow_two,t] using hh.symm
  have hYrel : Y=(W:ℂ)*conj L*X := by
    calc
      _=(conj L*L)*Y := by rw [hLc,one_mul]
      _=conj L*((W:ℂ)*X) := by rw [mul_assoc,← hLrel]
      _=_ := by ring
  have hYim : Y.im=W*(l*X.im-m*X.re) := by
    rw [hYrel,hLexp]
    norm_num [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.conj_re,Complex.conj_im] <;> ring
  have hi : t*X.im= -8 := (half_data (3*a) ha3).2
  have hyi : normSq Y*Y.im= -8 := (half_data a ha).2
  rw [htY,hYim] at hyi
  have hlin : W^3*m*(t*X.re)=8-8*l*W^3 := by
    linear_combination -hyi+l*W^3*hi
  have ht : t=X.re^2+X.im^2 := by simp [t,Complex.normSq_apply,pow_two]
  have haw : eta w=phase*(A:ℂ) := eta_tau (3*a) ha3
  have hav : eta v=phase*(D:ℂ) := eta_tau a ha
  have hQ : eta ((w/2+1)/2)=phase^2*(EtaSPhase.sFactor v*eta v) := by
    have hs := etaS39 v hv
    have hT := EtaProductPhase.etaProduct_T (-1/v)
    rw [hinv',← phase2,hs] at hT
    exact hT
  have hQ8 : eta ((w/2+1)/2)^8= -v^4*(D:ℂ)^8 := by
    calc
      _=(phase^2)^8*(EtaSPhase.sFactor v)^8*(eta v)^8 := by rw [hQ]; ring
      _=phase^24*v^4*(D:ℂ)^8 := by rw [sf8,hav]; ring
      _=_ := by rw [phase24]; ring
  have hden : phase^8*eta w^8=phase^16*(A:ℂ)^8 := by rw [haw]; ring
  have hden0 : phase^16*(A:ℂ)^8 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 16 hp) (pow_ne_zero 8 hAC)
  have hpn : normSq (phase^16)=1 := by rw [map_pow,phaseNorm,one_pow]
  have hpc : conj (phase^16)*phase^16=1 := by
    rw [mul_comm,Complex.mul_conj,hpn,Complex.ofReal_one]
  have hZform : Z*(phase^16*(A:ℂ)^8)= -v^4*(D:ℂ)^8 := by
    dsimp only [Z]
    rw [hden,hQ8]
    exact div_mul_cancel₀ _ hden0
  have hJ : (W:ℂ)*Z=J := by
    apply mul_right_cancel₀ hden0
    calc
      _=(W:ℂ)*(-v^4*(D:ℂ)^8) := by rw [mul_assoc,hZform]
      _= -v^4*((W:ℂ)*(D:ℂ)^8) := by ring
      _= -9*v^4*(A:ℂ)^8 := by rw [hWC]; ring
      _=J*(phase^16*(A:ℂ)^8) := by
        dsimp only [J]
        calc
          _= -9*v^4*(A:ℂ)^8*(conj (phase^16)*phase^16) := by rw [hpc]; ring
          _=_ := by ring
  have hJn : normSq J=256 := by
    dsimp only [J]
    simp only [map_mul,map_pow,Complex.normSq_conj,phaseNorm,hvnorm,one_pow,
      one_mul,mul_one] <;> norm_num [Complex.normSq_apply]
  have hJre : J.re=(15*d-7)/4 := by
    dsimp only [J,d]
    rw [phase16,hv4]
    simp only [map_div₀,map_add,map_neg,map_one,map_mul,map_ofNat,conj_ofReal,conj_I]
    norm_num [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.div_natCast_re,Complex.div_natCast_im,
      Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im] <;> ring
  have hchild := eta_child (w/2) hw2
  rw [show 2*(w/2)=w by ring] at hchild
  change (eta (w/2)/eta w)^24=Z*(Z-16) at hchild
  have hcyc : (W:ℂ)^2*(eta (w/2)/eta w)^24=J*(J-16*(W:ℂ)) := by
    rw [hchild]
    calc
      _=((W:ℂ)*Z)*((W:ℂ)*Z-16*(W:ℂ)) := by ring
      _=_ := by rw [hJ]
  have hAn : normSq (A:ℂ) ≠ 0 := fun h => hAC (Complex.normSq_eq_zero.mp h)
  have htform : t=(normSq b/normSq (A:ℂ))^8 := by
    rw [div_pow]
    apply (eq_div_iff (pow_ne_zero 8 hAn)).2
    have hh := congrArg normSq hX
    simpa only [map_mul,map_pow,phaseNorm,one_pow,one_mul] using hh
  have hnormX : normSq (eta (w/2)/eta w)^24=t^3 := by
    rw [haw,Complex.normSq_div,map_mul,phaseNorm,one_mul,htform,← pow_mul] <;> norm_num
  have hn := congrArg normSq hcyc
  simp only [map_mul,map_pow,Complex.normSq_ofReal,hJn,hnormX] at hn
  have hJminus : normSq (J-16*(W:ℂ))=256-32*W*J.re+256*W^2 := by
    have hj := hJn
    rw [Complex.normSq_apply] at hj
    norm_num [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im]
    linear_combination hj
  rw [hJminus,hJre] at hn
  have hcycle : W^4*t^3=65536-2048*(15*d-7)*W+65536*W^2 := by
    linear_combination hn
  change y^4-y^3-y^2-y+1=0
  exact finish39 y d l m W t X.re X.im hy hd2 hd0 rfl hm2 hunit rfl ht hi hlin hcycle

private lemma q_triple (r : ℝ) : qN (3*r)=qN r^3 := by
  unfold AlgebraicReciprocity.q
  rw [← Real.exp_nat_mul]
  congr 1 <;> ring

private lemma q_double (r : ℝ) : qN (2*r)=qN r^2 := by
  unfold AlgebraicReciprocity.q
  rw [← Real.exp_nat_mul]
  congr 1 <;> ring

/-- Transport the half-line eta quotient back to the literal odd product. -/
private lemma FH_odd (r : ℝ) (hr : 0 < r) :
    F r/H r=Real.exp (Real.pi*r/24)*qPochR (-(qN r)) (qN r^2) := by
  have hq := real_nome r hr
  have hqabs : |-(qN r)|<1 := by simpa only [abs_neg,abs_of_pos hq.1] using hq.2
  have he := qPochR_self_even_odd (-(qN r)) hqabs
  rw [neg_sq] at he
  have hf : F r=Real.exp (-Real.pi*r/24)*
      (qPochR (-(qN r)) (qN r^2)*ER (qN r^2)) := by
    unfold AlgebraicReciprocity.F f
    rw [he]
  have hh : H r=Real.exp (-Real.pi*r/12)*ER (qN r^2) := by
    unfold AlgebraicReciprocity.H
    rw [q_double] <;> rfl
  apply (div_eq_iff (AlgebraicReciprocity.H_pos hr).ne').2
  rw [hf,hh]
  calc
    _=(Real.exp (Real.pi*r/24)*Real.exp (-Real.pi*r/12))*
        (qPochR (-(qN r)) (qN r^2)*ER (qN r^2)) := by
          rw [← Real.exp_add,show Real.pi*r/24+-Real.pi*r/12= -Real.pi*r/24 by ring]
    _=_ := by ring

/-- The exact degree-three class-invariant ratio in Entry 5.4.2. -/
theorem value39 :
    let a := Real.sqrt (13/3)
    let q := qN a
    let y := Real.exp (-Real.pi*a/12)*
      (qPochhammerInfinity (-(q:ℂ)) ((q:ℂ)^2)).re/
      (qPochhammerInfinity (-((q:ℂ)^3)) ((q:ℂ)^6)).re
    y^4-y^3-y^2-y+1=0 := by
  let a := Real.sqrt (13/3)
  let q := qN a
  let y := Real.exp (-Real.pi*a/12)*
    (qPochhammerInfinity (-(q:ℂ)) ((q:ℂ)^2)).re/
    (qPochhammerInfinity (-((q:ℂ)^3)) ((q:ℂ)^6)).re
  have ha : 0 < a := Real.sqrt_pos.2 (by norm_num)
  have ha2 : a^2=13/3 := Real.sq_sqrt (by norm_num)
  have hq := real_nome a ha
  have hqabs : |q|<1 := by
    change |qN a|<1
    rw [abs_of_pos hq.1]
    exact hq.2
  have hq2 : |q^2|<1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hqabs (by decide)
  have hq3 : |-(q^3)|<1 := by
    rw [abs_neg,abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hqabs (by decide)
  have hq6 : |q^6|<1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hqabs (by decide)
  have hp := congrArg Complex.re (Euler251Products.poch_cast (-q) (q^2) hq2)
  simp only [Complex.ofReal_re,Complex.ofReal_neg,Complex.ofReal_pow] at hp
  have hp' := congrArg Complex.re (Euler251Products.poch_cast (-(q^3)) (q^6) hq6)
  simp only [Complex.ofReal_re,Complex.ofReal_neg,Complex.ofReal_pow] at hp'
  have hP : qPochR (-(q^3)) (q^6) ≠ 0 := (qPochR_pos _ _ hq3 hq6).ne'
  have he : Real.exp (-Real.pi*a/12)*Real.exp (Real.pi*(3*a)/24)=
      Real.exp (Real.pi*a/24) := by
    rw [← Real.exp_add]; congr 1; ring
  have hratio : y=(F a/H a)/(F (3*a)/H (3*a)) := by
    dsimp only [y]
    rw [← hp,← hp',FH_odd a ha,FH_odd (3*a) (by positivity),q_triple]
    change Real.exp (-Real.pi*a/12)*qPochR (-q) (q^2)/qPochR (-(q^3)) (q^6)=
      Real.exp (Real.pi*a/24)*qPochR (-q) (q^2)/
        (Real.exp (Real.pi*(3*a)/24)*qPochR (-(q^3)) ((q^3)^2))
    rw [show (q^3)^2=q^6 by ring]
    apply (eq_div_iff (mul_ne_zero (Real.exp_pos _).ne' hP)).2
    calc
      _=(Real.exp (-Real.pi*a/12)*Real.exp (Real.pi*(3*a)/24))*
          qPochR (-q) (q^2) := by field_simp [hP] <;> ring
      _=_ := by rw [he]
  change y^4-y^3-y^2-y+1=0
  rw [hratio]
  exact cycle39 a ha ha2

end RNotes.PartI.Chapter05.ClassInvariant39Proof


