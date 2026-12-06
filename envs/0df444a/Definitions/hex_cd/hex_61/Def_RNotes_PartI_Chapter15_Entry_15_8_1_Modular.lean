-- Prove2me | Definitions.hex_cd.hex_61.Def_RNotes_PartI_Chapter15_Entry_15_8_1_Modular
-- name    : RNotes_PartI_Chapter15_Entry_15_8_1_Modular
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T20:35:02.381647+00:00
-- url     : https://prove2.me/theorems/cd61758a-3c26-5677-a327-a6dc2ba357e2
-- title:
--   Lost Notebook formalization support module PartI.Chapter15.Entry_15_8_1_Modular
-- statement:
--   Support module `RNotes.PartI.Chapter15.Entry_15_8_1_Modular` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 88 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter15.Entry_15_8_1_Modular of the rnote repository at 10f18208.

import Mathlib
import Definitions.hex_0a.hex_4e.Def_RNotes_PartIII_Chapter06_EtaQuotientModularity
import Definitions.hex_4a.hex_a0.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_EulerTaylor
import Definitions.hex_45.hex_50.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_ProductSeries
import Definitions.hex_9a.hex_7e.Def_RNotes_PartI_Chapter02_ProductDerivative

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartI.Chapter15.Entry1581Modular

open Complex Filter Matrix Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I
open scoped Topology BigOperators MatrixGroups ModularForm Manifold
open RNotes.PartIII.Chapter06
open RNotes.PartIII.Chapter06.EtaQuotientModularity
open RNotes.PartIII.Chapter06.Entry_6_4_3_Period
  (eulerDisk643 hasSum_qPochInfPS_complex643 hasSum_coeff_mul643)
open RNotes.PartI.Chapter02.ProductDerivative
open RNotesQseries.PartIV.Ch19
  (qPochInfPS coeff_qPochInfPS_eq_pentagonalSign constantCoeff_qPochInfPS)
open RNotesQseries.PartI.Ch04Franklin (pentagonalSign)

noncomputable section

def qp (z : ℂ) : ℂ := Function.Periodic.qParam 1 z

private lemma qp_exp (z : ℂ) : qp z = Complex.exp (2*(Real.pi:ℂ)*I*z) := by
  simp [qp,Function.Periodic.qParam]

private lemma qp_norm (z : ℍ) : ‖qp (z:ℂ)‖ < 1 :=
  Function.Periodic.norm_qParam_lt_one (by norm_num) z.im_pos

private lemma qp_scale (e : ℕ) (z : ℂ) : qp ((e:ℂ)*z)=qp z^e := by
  rw [qp_exp,qp_exp,← Complex.exp_nsmul]
  congr 1
  simp [nsmul_eq_mul] <;> ring

private def affine (u v : ℝ) (hu : 0 < u) (z : ℍ) : ℍ :=
  ⟨(u:ℂ)*(z:ℂ)+(v:ℂ), by
    simpa [Complex.mul_im,Complex.add_im] using mul_pos hu z.im_pos⟩

private lemma affine_coe (u v : ℝ) (hu : 0 < u) (z : ℍ) :
    ((affine u v hu z : ℍ):ℂ)=(u:ℂ)*(z:ℂ)+(v:ℂ) := rfl

private def scaleH (e : ℕ) (he : 0 < e) (z : ℍ) : ℍ :=
  affine (e:ℝ) 0 (by exact_mod_cast he) z

private lemma scaleH_coe (e : ℕ) (he : 0 < e) (z : ℍ) :
    ((scaleH e he z : ℍ):ℂ)=(e:ℂ)*(z:ℂ) := by simp [scaleH,affine_coe]

private def scaledE2 (e : ℕ) (he : 0 < e) (z : ℍ) : ℂ :=
  (e:ℂ)*EisensteinSeries.E2 (scaleH e he z)

private def Dfun (z : ℍ) : ℂ :=
  (scaledE2 1 (by decide) z-scaledE2 2 (by decide) z-
    scaledE2 7 (by decide) z+scaledE2 14 (by decide) z)/6

private lemma scaledE2_holo (e : ℕ) (he : 0 < e) : MDiff (scaledE2 e he) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z hz
  let τ : ℍ := ⟨z,hz⟩
  have hs := UpperHalfPlane.mdifferentiableAt_iff.mp
    (E2_mdifferentiable (scaleH e he τ))
  rw [scaleH_coe] at hs
  have hlin : DifferentiableAt ℂ (fun w : ℂ => (e:ℂ)*w) z := by fun_prop
  have hh := (hs.comp z hlin).const_mul (e:ℂ)
  apply (hh.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
  have hwe : 0 < ((e:ℂ)*w).im := by
    have he' : (0:ℝ)<e := by exact_mod_cast he
    simpa [Complex.mul_im] using mul_pos he' hw
  simp [Function.comp_def,scaledE2,scaleH,affine,
    UpperHalfPlane.ofComplex_apply_of_im_pos hw,
    UpperHalfPlane.ofComplex_apply_of_im_pos hwe]

private lemma Dfun_holo : MDiff Dfun := by
  have h1 := scaledE2_holo 1 (by decide)
  have h2 := scaledE2_holo 2 (by decide)
  have h7 := scaledE2_holo 7 (by decide)
  have h14 := scaledE2_holo 14 (by decide)
  have hh := ((h1.sub h2).sub h7).add h14
  have heq : Dfun = (fun _ : ℍ => (6:ℂ)⁻¹) *
      (scaledE2 1 (by decide) - scaledE2 2 (by decide) -
        scaledE2 7 (by decide) + scaledE2 14 (by decide)) := by
    funext z
    simp only [Dfun,Pi.mul_apply,Pi.add_apply,Pi.sub_apply]
    ring
  rw [heq]
  exact mdifferentiable_const.mul hh

-- The anomaly of e*E2(e*z) is independent of e after an integral
-- matrix factorization of diag(e,1)*gamma.
private def anomaly (γ : SL(2,ℤ)) (z : ℍ) : ℂ :=
  (1/(2*riemannZeta 2))*EisensteinSeries.D2 γ z

private lemma factor_transform (e : ℕ) (he : 0 < e) (γ γ' : SL(2,ℤ))
    (g H T : ℤ) (hg : 0 < g) (hH : 0 < H)
    (hgh : g*H=(e:ℤ))
    (ha : γ' 0 0*g=(e:ℤ)*γ 0 0)
    (hc : γ' 1 0*g=γ 1 0)
    (hb : γ' 0 0*T+γ' 0 1*H=(e:ℤ)*γ 0 1)
    (hd : γ' 1 0*T+γ' 1 1*H=γ 1 1)
    (z : ℍ) :
    (scaledE2 e he ∣[(2:ℤ)] γ) z =
      ((g:ℂ)/(H:ℂ))*EisensteinSeries.E2
        (affine ((g:ℝ)/(H:ℝ)) ((T:ℝ)/(H:ℝ))
          (div_pos (by exact_mod_cast hg) (by exact_mod_cast hH)) z) -
        anomaly γ z := by
  let w := affine ((g:ℝ)/(H:ℝ)) ((T:ℝ)/(H:ℝ))
    (div_pos (by exact_mod_cast hg) (by exact_mod_cast hH)) z
  have hH0 : (H:ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  have hden : UpperHalfPlane.denom γ z ≠ 0 :=
    UpperHalfPlane.denom_ne_zero _ z
  have hden' : UpperHalfPlane.denom γ' w ≠ 0 :=
    UpperHalfPlane.denom_ne_zero _ w
  have hw : (w:ℂ)=((g:ℂ)*(z:ℂ)+(T:ℂ))/(H:ℂ) := by
    dsimp [w,affine]
    push_cast
    ring
  have hgh' : (g:ℂ)*(H:ℂ)=(e:ℂ) := by exact_mod_cast hgh
  have ha' : (γ' 0 0:ℂ)*(g:ℂ)=(e:ℂ)*(γ 0 0:ℂ) := by exact_mod_cast ha
  have hc' : (γ' 1 0:ℂ)*(g:ℂ)=(γ 1 0:ℂ) := by exact_mod_cast hc
  have hb' : (γ' 0 0:ℂ)*(T:ℂ)+(γ' 0 1:ℂ)*(H:ℂ)=(e:ℂ)*(γ 0 1:ℂ) := by
    exact_mod_cast hb
  have hd' : (γ' 1 0:ℂ)*(T:ℂ)+(γ' 1 1:ℂ)*(H:ℂ)=(γ 1 1:ℂ) := by
    exact_mod_cast hd
  have hdeneq : UpperHalfPlane.denom γ' w=UpperHalfPlane.denom γ z/(H:ℂ) := by
    rw [ModularGroup.denom_apply γ' w,ModularGroup.denom_apply γ z,hw]
    field_simp [hH0]
    linear_combination hc'*(z:ℂ)+hd'
  have hnumeq : (γ' 0 0:ℂ)*(w:ℂ)+(γ' 0 1:ℂ)=
      (e:ℂ)*((γ 0 0:ℂ)*(z:ℂ)+(γ 0 1:ℂ))/(H:ℂ) := by
    rw [hw]
    field_simp [hH0]
    linear_combination ha'*(z:ℂ)+hb'
  have hact : scaleH e he (γ • z)=γ' • w := by
    apply UpperHalfPlane.coe_injective
    rw [scaleH_coe,UpperHalfPlane.coe_specialLinearGroup_apply γ z,
      UpperHalfPlane.coe_specialLinearGroup_apply γ' w]
    change (e:ℂ)*(((γ 0 0:ℂ)*(z:ℂ)+(γ 0 1:ℂ)) /
      ((γ 1 0:ℂ)*(z:ℂ)+(γ 1 1:ℂ))) =
      ((γ' 0 0:ℂ)*(w:ℂ)+(γ' 0 1:ℂ)) /
        ((γ' 1 0:ℂ)*(w:ℂ)+(γ' 1 1:ℂ))
    rw [hnumeq,← ModularGroup.denom_apply γ' w,hdeneq,ModularGroup.denom_apply γ z]
    have hdn : (γ 1 0:ℂ)*(z:ℂ)+(γ 1 1:ℂ) ≠ 0 := by
      simpa only [ModularGroup.denom_apply] using hden
    field_simp [hH0,hdn] <;> ring
  have hE := congrFun (EisensteinSeries.E2_slash_action γ') w
  simp only [ModularForm.SL_slash_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hE
  let L : ℂ := 1/(2*riemannZeta 2)
  let den := UpperHalfPlane.denom γ z
  let C' : ℂ := (γ' 1 0:ℂ)
  let C : ℂ := (γ 1 0:ℂ)
  have hden0 : den ≠ 0 := hden
  change EisensteinSeries.E2 (γ' • w)*UpperHalfPlane.denom γ' w^(-(2:ℤ)) =
    EisensteinSeries.E2 w-L*EisensteinSeries.D2 γ' w at hE
  have hneg (u : ℂ) : u^(-(2:ℤ)) = (u^2)⁻¹ := by
    rw [show (-(2:ℤ)) = -((2:ℕ):ℤ) by decide, _root_.zpow_neg, zpow_natCast]
  have hE' : EisensteinSeries.E2 (γ' • w) =
    (EisensteinSeries.E2 w-L*(2*(Real.pi:ℂ)*I*C'/(den/(H:ℂ))))*
      (den/(H:ℂ))^2 := by
    rw [EisensteinSeries.D2,hdeneq] at hE
    change _*(den/(H:ℂ))^(-(2:ℤ)) =
      EisensteinSeries.E2 w-L*(2*(Real.pi:ℂ)*I*C'/(den/(H:ℂ))) at hE
    rw [hneg] at hE
    exact (mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ (div_ne_zero hden0 hH0))).mp hE
  rw [ModularForm.SL_slash_apply,scaledE2,hact,hE']
  change (e:ℂ)*((EisensteinSeries.E2 w-L*(2*(Real.pi:ℂ)*I*C'/(den/(H:ℂ))))*
    (den/(H:ℂ))^2)*den^(-(2:ℤ)) =
      ((g:ℂ)/(H:ℂ))*EisensteinSeries.E2 w-L*(2*(Real.pi:ℂ)*I*C/den)
  rw [hneg]
  have hce : (e:ℂ)*C'=C*(H:ℂ) := by
    change (e:ℂ)*(γ' 1 0:ℂ)=(γ 1 0:ℂ)*(H:ℂ)
    linear_combination -(γ' 1 0:ℂ)*hgh'+(H:ℂ)*hc'
  calc
    _ = ((e:ℂ)/(H:ℂ)^2)*EisensteinSeries.E2 w-
        L*(2*(Real.pi:ℂ)*I*((e:ℂ)*C')/((H:ℂ)*den)) := by
          field_simp [hH0,hden0] <;> ring
    _ = _ := by rw [hce,← hgh']; field_simp [hH0,hden0] <;> ring

-- A convenient pointwise version obtained without the previous large
-- denominator normalization.
private lemma factor_transform_easy (e : ℕ) (he : 0 < e) (γ γ' : SL(2,ℤ))
    (g H T : ℤ) (hg : 0 < g) (hH : 0 < H)
    (hgh : g*H=(e:ℤ))
    (ha : γ' 0 0*g=(e:ℤ)*γ 0 0)
    (hc : γ' 1 0*g=γ 1 0)
    (hb : γ' 0 0*T+γ' 0 1*H=(e:ℤ)*γ 0 1)
    (hd : γ' 1 0*T+γ' 1 1*H=γ 1 1)
    (z : ℍ) :
    (scaledE2 e he ∣[(2:ℤ)] γ) z =
      ((g:ℂ)/(H:ℂ))*EisensteinSeries.E2
        (affine ((g:ℝ)/(H:ℝ)) ((T:ℝ)/(H:ℝ))
          (div_pos (by exact_mod_cast hg) (by exact_mod_cast hH)) z) -
        anomaly γ z :=
  factor_transform e he γ γ' g H T hg hH hgh ha hc hb hd z

-- Integral matrix factorization for every cusp, with positive diagonal
-- entries; this is just the Bezout decomposition of the first column.
private lemma decompose (e : ℕ) (he : 0 < e) (γ : SL(2,ℤ)) :
    ∃ γ' : SL(2,ℤ), ∃ g H T : ℤ, 0 < g ∧ 0 < H ∧
      g*H=(e:ℤ) ∧ γ' 0 0*g=(e:ℤ)*γ 0 0 ∧ γ' 1 0*g=γ 1 0 ∧
      γ' 0 0*T+γ' 0 1*H=(e:ℤ)*γ 0 1 ∧
      γ' 1 0*T+γ' 1 1*H=γ 1 1 := by
  let a : ℤ := γ 0 0
  let b : ℤ := γ 0 1
  let c : ℤ := γ 1 0
  let d : ℤ := γ 1 1
  have hdet : a*d-b*c=1 := by
    simpa only [a,b,c,d,Matrix.det_fin_two] using γ.property
  by_cases hc0 : c=0
  · let γ' : SL(2,ℤ) := ⟨!![a,(e:ℤ)*b;0,d],by
      rw [Matrix.det_fin_two_of]
      simpa [hc0] using hdet⟩
    refine ⟨γ',(e:ℤ),1,0,by exact_mod_cast he,by norm_num,by ring,?_,?_,?_,?_⟩
    · change a*(e:ℤ)=(e:ℤ)*a
      ring
    · change (0:ℤ)*(e:ℤ)=c
      simp [hc0]
    · change a*0+((e:ℤ)*b)*1=(e:ℤ)*b
      ring
    · change (0:ℤ)*0+d*1=d
      ring
  · let g : ℕ := Int.gcd ((e:ℤ)*a) c
    have hg : 0 < g := Int.gcd_pos_of_ne_zero_right _ hc0
    obtain ⟨A,C,hAC,hA,hC⟩ := Int.exists_gcd_one
      (show 0 < Int.gcd ((e:ℤ)*a) c from hg)
    change (e:ℤ)*a=A*(g:ℤ) at hA
    change c=C*(g:ℤ) at hC
    let B : ℤ := -Int.gcdB A C
    let D : ℤ := Int.gcdA A C
    have hAD : A*D-B*C=1 := by
      have hh := Int.gcd_eq_gcd_ab A C
      rw [hAC] at hh
      dsimp [B,D]
      push_cast at hh
      linear_combination -hh
    let H : ℤ := A*d-C*((e:ℤ)*b)
    let T : ℤ := D*((e:ℤ)*b)-B*d
    have hgh : (g:ℤ)*H=(e:ℤ) := by
      calc
        _ = (A*(g:ℤ))*d-((e:ℤ)*b)*(C*(g:ℤ)) := by dsimp [H]; ring
        _ = _ := by rw [← hA,← hC]; linear_combination (e:ℤ)*hdet
    have hH : 0 < H := by
      by_contra! hn
      have hh : (g:ℤ)*H ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
      have he' : (0:ℤ)<e := by exact_mod_cast he
      linarith
    let γ' : SL(2,ℤ) := ⟨!![A,B;C,D],by
      rw [Matrix.det_fin_two_of]; exact hAD⟩
    refine ⟨γ',(g:ℤ),H,T,by exact_mod_cast hg,hH,hgh,hA.symm,hC.symm,?_,?_⟩
    · change A*T+B*H=(e:ℤ)*b
      dsimp [T,H]
      linear_combination ((e:ℤ)*b)*hAD
    · change C*T+D*H=d
      dsimp [T,H]
      linear_combination d*hAD

private lemma scaled_at_level (e : ℕ) (he : 0 < e) (hed : e ∣ 14)
    (γ : SL(2,ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 14) (z : ℍ) :
    (scaledE2 e he ∣[(2:ℤ)] γ) z=scaledE2 e he z-anomaly γ z := by
  have h14 : (14:ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (CongruenceSubgroup.Gamma0_mem.1 hγ)
  have hd : (e:ℤ) ∣ γ 1 0 := dvd_trans (by exact_mod_cast hed) h14
  obtain ⟨c,hc⟩ := hd
  have hdet : γ 0 0*γ 1 1-γ 0 1*γ 1 0=1 := by
    simpa only [Matrix.det_fin_two] using γ.property
  let γ' : SL(2,ℤ) := ⟨!![γ 0 0,(e:ℤ)*γ 0 1;c,γ 1 1],by
    rw [Matrix.det_fin_two_of]
    rw [hc] at hdet
    linear_combination hdet⟩
  have h := factor_transform_easy e he γ γ' (e:ℤ) 1 0
    (by exact_mod_cast he) (by norm_num) (by ring)
    (by change γ 0 0*(e:ℤ)=(e:ℤ)*γ 0 0; ring)
    (by change c*(e:ℤ)=γ 1 0; rw [hc]; ring)
    (by change γ 0 0*0+((e:ℤ)*γ 0 1)*1=(e:ℤ)*γ 0 1; ring)
    (by change c*0+γ 1 1*1=γ 1 1; ring) z
  simpa [scaledE2,scaleH] using h

private lemma Dslash_point (γ : SL(2,ℤ)) (z : ℍ) :
    (Dfun ∣[(2:ℤ)] γ) z =
      ((scaledE2 1 (by decide) ∣[(2:ℤ)] γ) z-
       (scaledE2 2 (by decide) ∣[(2:ℤ)] γ) z-
       (scaledE2 7 (by decide) ∣[(2:ℤ)] γ) z+
       (scaledE2 14 (by decide) ∣[(2:ℤ)] γ) z)/6 := by
  simp only [ModularForm.SL_slash_apply,Dfun]
  ring

private lemma Dfun_slash :
    ∀ γ ∈ Gamma0Real 14, Dfun ∣[(2:ℤ)] γ=Dfun := by
  intro γ hγ
  rcases hγ with ⟨g,hg,rfl⟩
  funext z
  change (Dfun ∣[(2:ℤ)] g) z = Dfun z
  rw [Dslash_point]
  rw [scaled_at_level 1 (by decide) (by decide) g hg z,
      scaled_at_level 2 (by decide) (by decide) g hg z,
      scaled_at_level 7 (by decide) (by decide) g hg z,
      scaled_at_level 14 (by decide) (by decide) g hg z]
  unfold Dfun
  ring

private lemma affine_bdd (u v : ℝ) (hu : 0 < u) :
    IsBoundedAtImInfty (fun z => EisensteinSeries.E2 (affine u v hu z)) := by
  obtain ⟨M,A,hA⟩ := isBoundedAtImInfty_iff.mp EisensteinSeries.isBoundedAtImInfty_E2
  apply isBoundedAtImInfty_iff.mpr
  refine ⟨M,A/u,fun z hz => hA _ ?_⟩
  change A ≤ ((u:ℂ)*(z:ℂ)+(v:ℂ)).im
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero]
  simpa only [UpperHalfPlane.coe_im,mul_comm] using (div_le_iff₀ hu).1 hz

private lemma corrected_scaled_bdd (e : ℕ) (he : 0 < e) (γ : SL(2,ℤ)) :
    IsBoundedAtImInfty (fun z => (scaledE2 e he ∣[(2:ℤ)] γ) z+anomaly γ z) := by
  obtain ⟨γ',g,H,T,hg,hH,hgh,ha,hc,hb,hd⟩ := decompose e he γ
  let u : ℝ := (g:ℝ)/(H:ℝ)
  have hu : 0 < u := div_pos (by exact_mod_cast hg) (by exact_mod_cast hH)
  let v : ℝ := (T:ℝ)/(H:ℝ)
  have heq : (fun z => (scaledE2 e he ∣[(2:ℤ)] γ) z+anomaly γ z) =
      fun z => ((g:ℂ)/(H:ℂ))*EisensteinSeries.E2 (affine u v hu z) := by
    funext z
    rw [factor_transform_easy e he γ γ' g H T hg hH hgh ha hc hb hd z]
    dsimp [u,v]
    ring
  rw [heq]
  exact (BoundedAtFilter.smul ((g:ℂ)/(H:ℂ)) (affine_bdd u v hu))

private lemma Dfun_bdd {c : OnePoint ℝ} (hc : IsCusp c (Gamma0Real 14)) :
    c.IsBoundedAt Dfun 2 := by
  have hle : Gamma0Real 14 ≤ 𝒮ℒ := by
    intro g hg
    rcases hg with ⟨γ,hγ,rfl⟩
    exact ⟨γ,rfl⟩
  apply (OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono hle)).mpr
  intro γ hγ
  let E1 := fun z => (scaledE2 1 (by decide) ∣[(2:ℤ)] γ) z+anomaly γ z
  let E2 := fun z => (scaledE2 2 (by decide) ∣[(2:ℤ)] γ) z+anomaly γ z
  let E7 := fun z => (scaledE2 7 (by decide) ∣[(2:ℤ)] γ) z+anomaly γ z
  let E14 := fun z => (scaledE2 14 (by decide) ∣[(2:ℤ)] γ) z+anomaly γ z
  have h : Dfun ∣[(2:ℤ)] γ=(1/6:ℂ) • (E1-E2-E7+E14) := by
    funext z
    rw [Dslash_point]
    simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,E1,E2,E7,E14]
    ring
  rw [h]
  have h1 : BoundedAtFilter atImInfty E1 := corrected_scaled_bdd 1 (by decide) γ
  have h2 : BoundedAtFilter atImInfty E2 := corrected_scaled_bdd 2 (by decide) γ
  have h7 : BoundedAtFilter atImInfty E7 := corrected_scaled_bdd 7 (by decide) γ
  have h14 : BoundedAtFilter atImInfty E14 := corrected_scaled_bdd 14 (by decide) γ
  exact BoundedAtFilter.smul _ (((h1.sub h2).sub h7).add h14)

private def Dform : ModularForm (Gamma0Real 14) 2 where
  toSlashInvariantForm := {toFun := Dfun, slash_action_eq' := Dfun_slash}
  holo' := Dfun_holo
  bdd_at_cusps' := fun hc => Dfun_bdd hc

-- The five weight-four eta quotients; the index i=0 corresponds to V^(-2).
private def exps (i : Fin 5) (d : ℕ) : ℤ :=
  if d=1 ∨ d=14 then 4*(i.val:ℤ)-6 else
    if d=2 ∨ d=7 then 10-4*(i.val:ℤ) else 0

private def hexp (_ : ℕ) : ℤ := 6

private lemma div14 : (14:ℕ).divisors={1,2,7,14} := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem criterion (i : Fin 5) : EtaQuotientCriterion 14 (exps i) 4 := by
  refine ⟨by decide,by decide,?_,⟨2,by norm_num⟩,?_,?_,
    ⟨196,?_⟩,?_⟩
  · apply (etaQuotientWeight_eq_iff 14 (exps i) 4).2
    rw [div14]
    fin_cases i <;> decide +kernel
  · unfold etaInfinityNumerator
    rw [div14]
    fin_cases i <;> decide +kernel
  · unfold etaZeroNumerator
    rw [div14]
    fin_cases i <;> decide +kernel
  · fin_cases i <;> norm_num [etaCharacterArgument,div14,exps,
      Finset.prod_insert,_root_.zpow_neg,zpow_ofNat,zpow_negSucc] <;> decide +kernel
  · intro c hc
    rw [div14] at hc
    simp only [Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl <;> fin_cases i <;>
      norm_num [etaQuotientCuspOrder,etaQuotientCuspWidth,div14,exps,
        Finset.sum_insert] <;> decide +kernel

private theorem hcriterion : EtaQuotientCriterion 14 hexp 12 := by
  refine ⟨by decide,by decide,?_,⟨6,by norm_num⟩,by decide,by decide,
    ⟨(14:ℚ)^6,?_⟩,?_⟩
  · norm_num [etaQuotientWeight,div14,hexp,Finset.sum_insert]
  · norm_num [etaCharacterArgument,div14,hexp,Finset.prod_insert,zpow_ofNat]
  · intro c hc
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro d hd
    norm_num [hexp]

private def phase (z : ℂ) : ℂ := Complex.exp ((Real.pi:ℂ)*I*z/12)

private lemma phase24 (z : ℂ) : phase z^24=qp z := by
  rw [qp_exp]
  unfold phase
  rw [← Complex.exp_nsmul]
  congr 1
  norm_num [nsmul_eq_mul] <;> ring

private lemma eta_scale (d : ℕ) (z : ℂ) :
    ModularForm.eta ((d:ℂ)*z)=phase z^d*eulerDisk643 (qp z^d) := by
  have hp : Complex.exp ((Real.pi:ℂ)*I*((d:ℂ)*z)/12)=phase z^d := by
    unfold phase
    rw [← Complex.exp_nsmul]
    congr 1
    simp [nsmul_eq_mul] <;> ring
  have hq : EtaProductPhase.q ((d:ℂ)*z)=qp z^d := by
    rw [← qp_scale]
    simp [EtaProductPhase.q,qp_exp]
  rw [EtaSTTransform.eta_eq_etaProduct,EtaProductPhase.etaProduct,hp,hq]
  rfl

private lemma eta_product_add (r s : ℕ → ℤ) (z : ℍ) :
    etaQuotient 14 r (z:ℂ)*etaQuotient 14 s (z:ℂ)=
      etaQuotient 14 (fun d => r d+s d) (z:ℂ) := by
  unfold etaQuotient
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro d hd
  rw [zpow_add₀ (ModularForm.eta_ne_zero (eta_scaled_mem_upper hd z.im_pos))]

private def Eps (d : ℕ) : PowerSeries ℂ :=
  if hd : d ≠ 0 then PowerSeries.expand d hd (qPochInfPS ℂ) else 1

private def Ecoeff (n : ℕ) : ℂ :=
  if n=0 then 1 else -24*(ArithmeticFunction.sigma 1 n:ℂ)

private def E2ps (d : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => if d ∣ n then Ecoeff (n/d) else 0

private def DPS : PowerSeries ℂ :=
  (1/6:ℂ) • (E2ps 1-PowerSeries.C 2*E2ps 2-PowerSeries.C 7*E2ps 7+PowerSeries.C 14*E2ps 14)

private def HPS : PowerSeries ℂ := (Eps 1*Eps 2*Eps 7*Eps 14)^6

private def rowPS (i : Fin 5) : PowerSeries ℂ :=
  PowerSeries.X^i.val*(Eps 1*Eps 14)^(4*i.val)*(Eps 2*Eps 7)^(16-4*i.val)

private def Hval (q : ℂ) : ℂ :=
  (eulerDisk643 q*eulerDisk643 (q^2)*eulerDisk643 (q^7)*eulerDisk643 (q^14))^6

private def rowVal (i : Fin 5) (q : ℂ) : ℂ :=
  q^i.val*(eulerDisk643 q*eulerDisk643 (q^14))^(4*i.val)*
    (eulerDisk643 (q^2)*eulerDisk643 (q^7))^(16-4*i.val)

private lemma H_value (z : ℍ) :
    etaQuotient 14 hexp (z:ℂ)=qp (z:ℂ)^6*Hval (qp (z:ℂ)) := by
  unfold etaQuotient Hval
  rw [div14]
  norm_num [Finset.prod_insert,hexp,zpow_natCast,eta_scale,← phase24]
  <;> ring

private lemma row_value (i : Fin 5) (z : ℍ) :
    etaQuotient 14 (exps i) (z:ℂ)*etaQuotient 14 hexp (z:ℂ)=
      qp (z:ℂ)^6*rowVal i (qp (z:ℂ)) := by
  rw [eta_product_add]
  unfold etaQuotient rowVal
  rw [div14]
  fin_cases i <;> norm_num [Finset.prod_insert,exps,hexp,zpow_natCast,
    eta_scale,← phase24] <;> ring

private def Realizes (p : PowerSeries ℂ) (q a : ℂ) : Prop :=
  HasSum (fun n : ℕ => p.coeff n*q^n) a

private lemma real_mul {p r : PowerSeries ℂ} {q a b : ℂ}
    (hp : Realizes p q a) (hr : Realizes r q b) : Realizes (p*r) q (a*b) :=
  hasSum_coeff_mul643 p r q a b hp hr

private lemma real_X (q : ℂ) (n : ℕ) : Realizes (PowerSeries.X^n) q (q^n) := by
  unfold Realizes
  have h := hasSum_single (f := fun m : ℕ => ((PowerSeries.X:PowerSeries ℂ)^n).coeff m*q^m)
    n (fun m hm => by simp [PowerSeries.coeff_X_pow,hm])
  simpa [PowerSeries.coeff_X_pow] using h

private lemma real_pow {p : PowerSeries ℂ} {q a : ℂ}
    (hp : Realizes p q a) (n : ℕ) : Realizes (p^n) q (a^n) := by
  induction n with
  | zero => simpa only [pow_zero] using real_X q 0
  | succ n ih => simpa only [pow_succ] using real_mul ih hp

private lemma real_eps (d : ℕ) (hd : d ≠ 0) (q : ℂ) (hq : ‖q‖<1) :
    Realizes (Eps d) q (eulerDisk643 (q^d)) := by
  have hqd : ‖q^d‖<1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq hd
  let g : ℕ → ℕ := fun n => d*n
  have hi : Function.Injective g := fun a b h => mul_left_cancel₀ hd h
  have hout : ∀ n ∉ Set.range g, (Eps d).coeff n*q^n=0 := by
    intro n hn
    have hnd : ¬ d ∣ n := by
      rintro ⟨k,hk⟩
      exact hn ⟨k,hk.symm⟩
    simp only [Eps,dif_pos hd,PowerSeries.coeff_expand,if_neg hnd,zero_mul]
  unfold Realizes
  apply (hi.hasSum_iff hout).mp
  have h := hasSum_qPochInfPS_complex643 (q^d) hqd
  convert h using 1
  funext n
  change (Eps d).coeff (d*n)*q^(d*n)=(qPochInfPS ℂ).coeff n*(q^d)^n
  rw [Eps,dif_pos hd,PowerSeries.coeff_expand_mul,pow_mul]

private lemma real_E2 (d : ℕ) (hd : 0 < d) (z : ℍ) :
    Realizes (E2ps d) (qp (z:ℂ)) (EisensteinSeries.E2 (scaleH d hd z)) := by
  let g : ℕ → ℕ := fun n => d*n
  have hi : Function.Injective g := fun a b h => mul_left_cancel₀ hd.ne' h
  have hout : ∀ n ∉ Set.range g, (E2ps d).coeff n*qp (z:ℂ)^n=0 := by
    intro n hn
    have hnd : ¬ d ∣ n := by
      rintro ⟨k,hk⟩
      exact hn ⟨k,hk.symm⟩
    simp [E2ps,hnd]
  unfold Realizes
  apply (hi.hasSum_iff hout).mp
  have h : HasSum (fun n : ℕ => Ecoeff n * qp ((d:ℂ)*(z:ℂ))^n)
      (EisensteinSeries.E2 (scaleH d hd z)) := by
    simpa only [Ecoeff,qp_exp,scaleH_coe,smul_eq_mul] using
      (EisensteinSeries.hasSum_qExpansion_E2 (z := scaleH d hd z))
  rw [qp_scale] at h
  refine h.congr_fun ?_
  intro n
  change (E2ps d).coeff (d*n)*qp (z:ℂ)^(d*n) =
    Ecoeff n*(qp (z:ℂ)^d)^n
  rw [E2ps,PowerSeries.coeff_mk,if_pos (dvd_mul_right d n),
    Nat.mul_div_cancel_left _ hd,pow_mul]

private lemma real_D (z : ℍ) : Realizes DPS (qp (z:ℂ)) (Dfun z) := by
  have h1 := real_E2 1 (by decide) z
  have h2 := real_E2 2 (by decide) z
  have h7 := real_E2 7 (by decide) z
  have h14 := real_E2 14 (by decide) z
  unfold Realizes at *
  have h := (((h1.sub (h2.mul_left (2:ℂ))).sub (h7.mul_left (7:ℂ))).add
    (h14.mul_left (14:ℂ))).mul_left (1/6:ℂ)
  have he : (1/6:ℂ)*(EisensteinSeries.E2 (scaleH 1 (by decide) z) -
      2*EisensteinSeries.E2 (scaleH 2 (by decide) z) -
      7*EisensteinSeries.E2 (scaleH 7 (by decide) z) +
      14*EisensteinSeries.E2 (scaleH 14 (by decide) z)) = Dfun z := by
    unfold Dfun scaledE2
    norm_num <;> ring
  rw [← he]
  refine h.congr_fun ?_
  intro n
  simp only [DPS,PowerSeries.coeff_smul,map_add,map_sub,smul_eq_mul]
  simp [PowerSeries.coeff_C_mul] <;> ring

private lemma real_H (q : ℂ) (hq : ‖q‖<1) : Realizes HPS q (Hval q) := by
  unfold HPS Hval
  have h := real_pow (real_mul (real_mul (real_mul
    (real_eps 1 (by decide) q hq) (real_eps 2 (by decide) q hq))
    (real_eps 7 (by decide) q hq)) (real_eps 14 (by decide) q hq)) 6
  simpa only [pow_one] using h

private lemma real_row (i : Fin 5) (q : ℂ) (hq : ‖q‖<1) :
    Realizes (rowPS i) q (rowVal i q) := by
  unfold rowPS rowVal
  have h := real_mul (real_mul (real_X q i.val)
    (real_pow (real_mul (real_eps 1 (by decide) q hq)
      (real_eps 14 (by decide) q hq)) (4*i.val)))
    (real_pow (real_mul (real_eps 2 (by decide) q hq)
      (real_eps 7 (by decide) q hq)) (16-4*i.val))
  simpa only [pow_one] using h

-- Small, exact finite coefficient comparison, including the common
-- denominator product. The coefficient ring of the series is complex;
-- all vectors in this certificate are integral.
private def vec (f : ℕ → ℤ) : List ℤ := (List.range 9).map f
private def atv (a : List ℤ) (n : ℕ) : ℤ := (a[n]?).getD 0
private def vmul (a b : List ℤ) : List ℤ :=
  vec fun n => ∑ j ∈ Finset.range (n+1), atv a j*atv b (n-j)
private def vadd (a b : List ℤ) : List ℤ := vec fun n => atv a n+atv b n
private def vsub (a b : List ℤ) : List ℤ := vec fun n => atv a n-atv b n
private def vc (c : ℤ) : List ℤ := vec fun n => if n=0 then c else 0
private def vx (m : ℕ) : List ℤ := vec fun n => if n=m then 1 else 0
private def ve (d : ℕ) : List ℤ :=
  vec fun n => if d ∣ n then pentagonalSign (n/d) else 0
private def vpow (a : List ℤ) : ℕ → List ℤ
  | 0 => vc 1
  | n+1 => vmul (vpow a n) a

private def Rep (a : List ℤ) (p : PowerSeries ℂ) : Prop :=
  ∀ n ≤ 8, (atv a n:ℂ)=p.coeff n

private lemma vec_get (f : ℕ → ℤ) (n : ℕ) (hn : n≤8) :
    atv (vec f) n=f n := by
  have hh : n<9 := by omega
  simp [atv,vec,List.getElem?_map,List.getElem?_range hh]

private lemma rep_mul {a b : List ℤ} {p r : PowerSeries ℂ}
    (ha : Rep a p) (hb : Rep b r) : Rep (vmul a b) (p*r) := by
  intro n hn
  rw [vmul,vec_get _ _ hn,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j≤n := by have := Finset.mem_range.mp hj; omega
  rw [ha j (hj'.trans hn),hb (n-j) ((Nat.sub_le n j).trans hn)]

private lemma rep_add {a b : List ℤ} {p r : PowerSeries ℂ}
    (ha : Rep a p) (hb : Rep b r) : Rep (vadd a b) (p+r) := by
  intro n hn
  rw [vadd,vec_get _ _ hn,map_add]
  push_cast
  rw [ha n hn,hb n hn]

private lemma rep_sub {a b : List ℤ} {p r : PowerSeries ℂ}
    (ha : Rep a p) (hb : Rep b r) : Rep (vsub a b) (p-r) := by
  intro n hn
  rw [vsub,vec_get _ _ hn,map_sub]
  push_cast
  rw [ha n hn,hb n hn]

private lemma rep_c (c : ℤ) : Rep (vc c) (PowerSeries.C (c:ℂ)) := by
  intro n hn
  rw [vc,vec_get _ _ hn,PowerSeries.coeff_C]
  split_ifs <;> simp

private lemma rep_x (m : ℕ) : Rep (vx m) ((PowerSeries.X:PowerSeries ℂ)^m) := by
  intro n hn
  rw [vx,vec_get _ _ hn,PowerSeries.coeff_X_pow]
  split_ifs <;> simp

private lemma rep_pow {a : List ℤ} {p : PowerSeries ℂ} (ha : Rep a p) (n : ℕ) :
    Rep (vpow a n) (p^n) := by
  induction n with
  | zero => simpa [vpow] using rep_c 1
  | succ n ih => simpa only [vpow,pow_succ] using rep_mul ih ha

private lemma rep_e (d : ℕ) (hd : d ≠ 0) : Rep (ve d) (Eps d) := by
  intro n hn
  rw [ve,vec_get _ _ hn,Eps,dif_pos hd,PowerSeries.coeff_expand]
  split_ifs with h
  · rw [coeff_qPochInfPS_eq_pentagonalSign]
  · simp

private def hvec : List ℤ := vpow (vmul (vmul (vmul (ve 1) (ve 2)) (ve 7)) (ve 14)) 6
private def rowvec (i : Fin 5) : List ℤ :=
  vmul (vmul (vx i.val) (vpow (vmul (ve 1) (ve 14)) (4*i.val)))
    (vpow (vmul (ve 2) (ve 7)) (16-4*i.val))

private def dvec : List ℤ := [1,-4,-4,-16,-4,-24,-16,-4,-4]

private lemma rep_d : Rep dvec DPS := by
  intro n hn
  interval_cases n <;>
    norm_num [dvec,atv,DPS,E2ps,Ecoeff,PowerSeries.coeff_smul,
      PowerSeries.coeff_mk,PowerSeries.coeff_C_mul,
      ArithmeticFunction.sigma_one_apply,show (1:ℕ).divisors={1} by decide,
      show (2:ℕ).divisors={1,2} by decide,
      show (3:ℕ).divisors={1,3} by decide,
      show (4:ℕ).divisors={1,2,4} by decide,
      show (5:ℕ).divisors={1,5} by decide,
      show (6:ℕ).divisors={1,2,3,6} by decide,
      show (7:ℕ).divisors={1,7} by decide,
      show (8:ℕ).divisors={1,2,4,8} by decide,Finset.sum_insert]

private lemma rep_h : Rep hvec HPS :=
  rep_pow (rep_mul (rep_mul (rep_mul (rep_e 1 (by decide)) (rep_e 2 (by decide)))
    (rep_e 7 (by decide))) (rep_e 14 (by decide))) 6

private lemma rep_row (i : Fin 5) : Rep (rowvec i) (rowPS i) :=
  rep_mul (rep_mul (rep_x i.val)
    (rep_pow (rep_mul (rep_e 1 (by decide)) (rep_e 14 (by decide))) (4*i.val)))
    (rep_pow (rep_mul (rep_e 2 (by decide)) (rep_e 7 (by decide))) (16-4*i.val))

private def w (i : Fin 5) : ℤ := ![1,-14,19,-14,1] i

private def lhsvec : List ℤ := vmul (vmul dvec dvec) hvec
private def rhsvec : List ℤ :=
  vadd (vadd (vadd (vadd
    (vmul (vc 1) (rowvec 0)) (vmul (vc (-14)) (rowvec 1)))
    (vmul (vc 19) (rowvec 2))) (vmul (vc (-14)) (rowvec 3))) (vmul (vc 1) (rowvec 4))

private def RHS : PowerSeries ℂ := ∑ i : Fin 5, ((w i:ℂ) • rowPS i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem certificate : lhsvec=rhsvec := by
  have hh : hvec=[1, -6, 3, 46, -75, -114, 282, 66, -240] := by decide +kernel
  have h0 : rowvec 0=[1, 0, -16, 0, 104, 0, -320, -16, 260] := by decide +kernel
  have h1 : rowvec 1=[0, 1, -4, -10, 56, 25, -316, 70, 828] := by decide +kernel
  have h2 : rowvec 2=[0, 0, 1, -8, 12, 64, -210, -96, 1016] := by decide +kernel
  have h3 : rowvec 3=[0, 0, 0, 1, -12, 50, -40, -313, 868] := by decide +kernel
  have h4 : rowvec 4=[0, 0, 0, 0, 1, -16, 104, -320, 260] := by decide +kernel
  unfold lhsvec rhsvec
  rw [hh,h0,h1,h2,h3,h4]
  decide +kernel

private lemma rep_lhs : Rep lhsvec (DPS*DPS*HPS) :=
  rep_mul (rep_mul rep_d rep_d) rep_h

private lemma rep_rhs : Rep rhsvec RHS := by
  have h := rep_add (rep_add (rep_add (rep_add
    (rep_mul (rep_c 1) (rep_row 0)) (rep_mul (rep_c (-14)) (rep_row 1)))
    (rep_mul (rep_c 19) (rep_row 2))) (rep_mul (rep_c (-14)) (rep_row 3)))
    (rep_mul (rep_c 1) (rep_row 4))
  have he : RHS = (((PowerSeries.C ((1:ℤ):ℂ)*rowPS 0 +
      PowerSeries.C ((-14:ℤ):ℂ)*rowPS 1) +
      PowerSeries.C ((19:ℤ):ℂ)*rowPS 2) +
      PowerSeries.C ((-14:ℤ):ℂ)*rowPS 3) +
      PowerSeries.C ((1:ℤ):ℂ)*rowPS 4 := by
    unfold RHS
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,PowerSeries.smul_eq_C_mul]
    change PowerSeries.C ((1:ℤ):ℂ)*rowPS 0 +
      (PowerSeries.C ((-14:ℤ):ℂ)*rowPS 1 +
      (PowerSeries.C ((19:ℤ):ℂ)*rowPS 2 +
      (PowerSeries.C ((-14:ℤ):ℂ)*rowPS 3 +
        PowerSeries.C ((1:ℤ):ℂ)*rowPS 4))) = _
    ac_rfl
  rw [he]
  exact h

private lemma small_coeff (n : ℕ) (hn : n ≤ 8) :
    (DPS*DPS*HPS-RHS).coeff n=0 := by
  have h := rep_lhs n hn
  rw [certificate] at h
  rw [rep_rhs n hn] at h
  rw [map_sub,← h,sub_self]

private lemma HPS_constant : HPS.coeff 0=1 := by
  simp [HPS,Eps,PowerSeries.coeff_zero_eq_constantCoeff_apply,constantCoeff_qPochInfPS]

-- The actual modular equality, without a modularity or coefficient assumption.
set_option maxHeartbeats 8000000 in
theorem differential_eta (z : ℍ) :
    Dfun z^2=∑ i : Fin 5, (w i:ℂ)*etaQuotient 14 (exps i) (z:ℂ) := by
  classical
  choose F hF using fun i : Fin 5 =>
    etaQuotientModularCriterion 14 (exps i) 4 (criterion i)
  obtain ⟨H,hH⟩ := etaQuotientModularCriterion 14 hexp 12 hcriterion
  let S : ModularForm (Gamma0Real 14) 4 :=
    ModularForm.mcast (by norm_num : (2:ℤ)+2=4) (Dform.mul Dform)
  let G : ModularForm (Gamma0Real 14) 4 :=
    S-∑ i : Fin 5, (w i:ℂ) • F i
  let Q := ModularForm.qExpansionAddHom (Γ := Gamma0Real 14)
    (by norm_num : (0:ℝ)<1) (gamma0_one_mem_strictPeriods 14) 4
  have hp := gamma0_one_mem_strictPeriods 14
  have hD : UpperHalfPlane.qExpansion 1 Dform=DPS := by
    ext n
    symm
    refine ModularFormClass.qExpansion_coeff_unique (f := Dform)
      (c := fun m => DPS.coeff m) (by norm_num : (0:ℝ)<1) hp ?_ n
    intro t
    have ht : Dform t = Dfun t := rfl
    rw [ht]
    simpa only [Realizes,smul_eq_mul,qp] using real_D t
  have hHp : UpperHalfPlane.qExpansion 1 H=(PowerSeries.X:PowerSeries ℂ)^6*HPS := by
    ext n
    symm
    refine ModularFormClass.qExpansion_coeff_unique (f := H)
      (c := fun m => ((PowerSeries.X:PowerSeries ℂ)^6*HPS).coeff m)
      (by norm_num : (0:ℝ)<1) hp ?_ n
    intro t
    rw [hH t,H_value]
    simpa only [Realizes,smul_eq_mul,qp] using
      real_mul (real_X (qp (t:ℂ)) 6) (real_H _ (qp_norm t))
  have hrow (i : Fin 5) :
      UpperHalfPlane.qExpansion 1 (F i)*UpperHalfPlane.qExpansion 1 H=
        (PowerSeries.X:PowerSeries ℂ)^6*rowPS i := by
    rw [← ModularForm.qExpansion_mul (by norm_num : (0:ℝ)<1) hp]
    ext n
    symm
    refine ModularFormClass.qExpansion_coeff_unique (f := (F i).mul H)
      (c := fun m => ((PowerSeries.X:PowerSeries ℂ)^6*rowPS i).coeff m)
      (by norm_num : (0:ℝ)<1) hp ?_ n
    intro t
    change HasSum _ (F i t*H t)
    rw [hF i t,hH t,row_value]
    simpa only [Realizes,smul_eq_mul,qp] using
      real_mul (real_X (qp (t:ℂ)) 6) (real_row i _ (qp_norm t))
  have hsum : UpperHalfPlane.qExpansion 1 (∑ i : Fin 5, (w i:ℂ) • F i :
      ModularForm (Gamma0Real 14) 4)=∑ i : Fin 5, (w i:ℂ) • UpperHalfPlane.qExpansion 1 (F i) := by
    change Q (∑ i : Fin 5, (w i:ℂ) • F i)=_
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact ModularForm.qExpansion_smul (by norm_num : (0:ℝ)<1) hp _ (F i)
  have hS : UpperHalfPlane.qExpansion 1 S=DPS*DPS := by
    change UpperHalfPlane.qExpansion 1 (Dform.mul Dform)=_
    rw [ModularForm.qExpansion_mul (by norm_num : (0:ℝ)<1) hp,hD]
  have hGexp : UpperHalfPlane.qExpansion 1 G =
      DPS*DPS-(∑ i : Fin 5, ((w i:ℂ) • UpperHalfPlane.qExpansion 1 (F i))) := by
    change Q (S-∑ i : Fin 5, (w i:ℂ) • F i)=_
    rw [map_sub]
    change UpperHalfPlane.qExpansion 1 S -
      UpperHalfPlane.qExpansion 1 (∑ i : Fin 5, (w i:ℂ) • F i :
        ModularForm (Gamma0Real 14) 4)=_
    rw [hS,hsum]
  have hG : UpperHalfPlane.qExpansion 1 G*UpperHalfPlane.qExpansion 1 H=
      (PowerSeries.X:PowerSeries ℂ)^6*(DPS*DPS*HPS-RHS) := by
    rw [hGexp,sub_mul,Finset.sum_mul]
    have hh : (∑ i : Fin 5, ((w i:ℂ) • UpperHalfPlane.qExpansion 1 (F i))*
        UpperHalfPlane.qExpansion 1 H)=
          (PowerSeries.X:PowerSeries ℂ)^6*RHS := by
      rw [RHS,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [smul_mul_assoc,hrow i,mul_smul_comm]
    rw [hh,hHp]
    ring
  rw [hHp] at hG
  have heq : (PowerSeries.X:PowerSeries ℂ)^6*(UpperHalfPlane.qExpansion 1 G*HPS)=
      PowerSeries.X^6*(DPS*DPS*HPS-RHS) := by
    calc
      _ = UpperHalfPlane.qExpansion 1 G*(PowerSeries.X^6*HPS) := by ring
      _ = _ := hG
  have hcancel := mul_left_cancel₀ (pow_ne_zero 6 PowerSeries.X_ne_zero) heq
  have hoH : HPS.order=0 := by
    apply le_antisymm _ bot_le
    exact PowerSeries.order_le 0 (by rw [HPS_constant]; norm_num)
  have ho : (UpperHalfPlane.qExpansion 1 G).order=(DPS*DPS*HPS-RHS).order := by
    rw [← hcancel,PowerSeries.order_mul,hoH,add_zero]
  have hz : (9:ℕ∞)≤(DPS*DPS*HPS-RHS).order :=
    PowerSeries.nat_le_order _ 9 (fun n hn => small_coeff n (by omega))
  have hzero : G=0 := by
    apply sturm_theorem 14 4 (by decide)
    intro n hn
    have hb : SturmBound 14 4=8 := by
      have hpr : Nat.primeFactors 14 = {2,7} := by
        rw [show (14:ℕ)=2*7 by norm_num,
          Nat.primeFactors_mul (by norm_num) (by norm_num),
          Nat.Prime.primeFactors (by decide : Nat.Prime 2),
          Nat.Prime.primeFactors (by decide : Nat.Prime 7)] <;> rfl
      norm_num [SturmBound,Gamma0_index,gamma0Rad,hpr,Finset.prod_insert]
    rw [hb] at hn
    change (UpperHalfPlane.qExpansion 1 G).coeff n=0
    apply PowerSeries.coeff_of_lt_order
    rw [ho]
    exact lt_of_lt_of_le (by exact_mod_cast (show n<9 by omega)) hz
  have he := congrArg (fun g : ModularForm (Gamma0Real 14) 4 => g z) hzero
  let evalZ : ModularForm (Gamma0Real 14) 4 →+ ℂ :=
    { toFun := fun f => f z
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hsumZ : (∑ i : Fin 5, (w i:ℂ) • F i :
      ModularForm (Gamma0Real 14) 4) z =
      ∑ i : Fin 5, (w i:ℂ)*etaQuotient 14 (exps i) (z:ℂ) := by
    change evalZ (∑ i : Fin 5, (w i:ℂ) • F i) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    change (w i:ℂ)*F i z = _
    rw [hF i z]
  change Dfun z*Dfun z -
    (∑ i : Fin 5, (w i:ℂ) • F i : ModularForm (Gamma0Real 14) 4) z = 0 at he
  rw [hsumZ] at he
  simpa only [pow_two] using sub_eq_zero.mp he

-- Logarithmic derivative bridge to the actual moving products.
private lemma moving_eq_disk (d : ℕ) (q : ℂ) :
    movingProduct d d q=eulerDisk643 (q^d) := by
  unfold movingProduct qPochhammerInfinity eulerDisk643
  apply tprod_congr
  intro n
  simp [qPochhammerFactor,pow_succ,mul_comm]

private lemma log_scaled (d : ℕ) (hd : 0 < d) (z : ℍ) :
    scaledE2 d hd z=(d:ℂ)-24*qp (z:ℂ)*movingLambertSum d d (qp (z:ℂ)) := by
  let t : ℂ := (z:ℂ)
  let A := fun u : ℂ => (d:ℂ)*u
  let B := fun u : ℂ => Complex.exp (((Real.pi:ℂ)*I*(d:ℂ)/12)*u)
  have hA : HasDerivAt A (d:ℂ) t := by
    simpa [A] using (hasDerivAt_id t).const_mul (d:ℂ)
  have hApos : 0 < (A t).im := by
    have hd' : (0:ℝ)<d := by exact_mod_cast hd
    simpa [A,t,Complex.mul_im] using mul_pos hd' z.im_pos
  have hη := ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hApos
  have hleft := logDeriv_comp hη hA.differentiableAt
  change logDeriv (ModularForm.eta ∘ A) t=logDeriv ModularForm.eta (A t)*deriv A t at hleft
  rw [hA.deriv] at hleft
  have heta : (ModularForm.eta ∘ A)=fun u => B u*movingProduct d d (qp u) := by
    funext u
    change ModularForm.eta ((d:ℂ)*u)=B u*movingProduct d d (qp u)
    rw [eta_scale,moving_eq_disk]
    have hp : phase u^d=B u := by
      unfold phase B
      rw [← Complex.exp_nsmul]
      congr 1
      simp [nsmul_eq_mul] <;> ring
    rw [hp]
  have hB : HasDerivAt B (B t*((Real.pi:ℂ)*I*(d:ℂ)/12)) t := by
    have hl : HasDerivAt (fun u : ℂ => ((Real.pi:ℂ)*I*(d:ℂ)/12)*u)
        ((Real.pi:ℂ)*I*(d:ℂ)/12) t := by
      simpa using (hasDerivAt_id t).const_mul ((Real.pi:ℂ)*I*(d:ℂ)/12)
    exact hl.cexp
  have hq : HasDerivAt qp (qp t*(2*(Real.pi:ℂ)*I)) t := by
    have hl : HasDerivAt (fun u : ℂ => (2*(Real.pi:ℂ)*I)*u)
      (2*(Real.pi:ℂ)*I) t := by simpa using (hasDerivAt_id t).const_mul (2*(Real.pi:ℂ)*I)
    have hqp : qp = (fun u : ℂ => Complex.exp (2*(Real.pi:ℂ)*I*u)) :=
      funext qp_exp
    rw [hqp]
    exact hl.cexp
  have hqnorm : ‖qp t‖<1 := qp_norm z
  have hM := differentiableAt_movingProduct d d hd hd hqnorm
  have hMne := movingProduct_ne_zero d d hd hd hqnorm
  have hBne : B t ≠ 0 := Complex.exp_ne_zero _
  have hright := logDeriv_mul t hBne hMne hB.differentiableAt
    (hM.comp t hq.differentiableAt)
  change logDeriv (fun u : ℂ => B u*movingProduct d d (qp u)) t =
    logDeriv B t + logDeriv (movingProduct d d ∘ qp) t at hright
  have hcomp := logDeriv_comp hM hq.differentiableAt
  rw [hq.deriv,logDeriv_movingProduct d d hd hd hqnorm] at hcomp
  rw [heta] at hleft
  rw [hright,hcomp] at hleft
  rw [logDeriv_apply B t,hB.deriv] at hleft
  have hη2 := ModularForm.logDeriv_eta_eq_E2 (scaleH d hd z)
  rw [scaleH_coe] at hη2
  change logDeriv ModularForm.eta (A t)=(Real.pi:ℂ)*I/12*EisensteinSeries.E2 (scaleH d hd z) at hη2
  rw [hη2] at hleft
  have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold scaledE2
  have hleft' : (Real.pi:ℂ)*I*(d:ℂ)/12*EisensteinSeries.E2 (scaleH d hd z)=
      (Real.pi:ℂ)*I*(d:ℂ)/12-
      movingLambertSum d d (qp t)*(qp t*(2*(Real.pi:ℂ)*I)) := by
    calc
      _ = (Real.pi:ℂ)*I/12*EisensteinSeries.E2 (scaleH d hd z)*(d:ℂ) := by ring
      _ = _ := by rw [← hleft]; field_simp [hBne] <;> ring
  apply mul_left_cancel₀ (mul_ne_zero hpi I_ne_zero)
  change (Real.pi:ℂ)*I*((d:ℂ)*EisensteinSeries.E2 (scaleH d hd z))=
    (Real.pi:ℂ)*I*((d:ℂ)-24*qp t*movingLambertSum d d (qp t))
  linear_combination 12*hleft'

-- Exact real specialization. The eta factors are expressed via their
-- phases, so negative eta powers are cancelled only after nonzero checks.
theorem squared_nome (q : ℂ) (hq : ‖q‖<1) (hq0 : q ≠ 0) :
    let a := eulerDisk643 q
    let b := eulerDisk643 (q^2)
    let c := eulerDisk643 (q^7)
    let d := eulerDisk643 (q^14)
    let v := q*(a*d/(b*c))^4
    let j := a*b*c*d
    let l := 1-4*(q*movingLambertSum 1 1 q+q*movingLambertSum 14 14 q-
      q*movingLambertSum 2 2 q-q*movingLambertSum 7 7 q)
    (v*l)^2=(q*j)^2*(1-14*v+19*v^2-14*v^3+v^4) := by
  let z : ℍ := ⟨Function.Periodic.invQParam 1 q,
    Function.Periodic.im_invQParam_pos_of_norm_lt_one (by norm_num) hq hq0⟩
  have hz : qp (z:ℂ)=q := Function.Periodic.qParam_right_inv (by norm_num) hq0
  have h := differential_eta z
  have hD : Dfun z=1-4*(q*movingLambertSum 1 1 q+q*movingLambertSum 14 14 q-
      q*movingLambertSum 2 2 q-q*movingLambertSum 7 7 q) := by
    unfold Dfun
    rw [log_scaled 1 (by decide),log_scaled 2 (by decide),log_scaled 7 (by decide),
      log_scaled 14 (by decide),hz]
    norm_num <;> ring
  let a := eulerDisk643 q
  let b := eulerDisk643 (q^2)
  let c := eulerDisk643 (q^7)
  let d := eulerDisk643 (q^14)
  have ha : a ≠ 0 := Entry_6_4_3_Period.eulerDisk_ne_zero643 hq
  have hpow (m : ℕ) (hm : m ≠ 0) : ‖q^m‖<1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq hm
  have hb : b ≠ 0 := Entry_6_4_3_Period.eulerDisk_ne_zero643 (hpow 2 (by decide))
  have hc : c ≠ 0 := Entry_6_4_3_Period.eulerDisk_ne_zero643 (hpow 7 (by decide))
  have hd : d ≠ 0 := Entry_6_4_3_Period.eulerDisk_ne_zero643 (hpow 14 (by decide))
  have hEta (i : Fin 5) :
      etaQuotient 14 (exps i) (z:ℂ) =
        (q*(a*b*c*d))^2*(q*(a*d/(b*c))^4)^((i.val:ℤ)-2) := by
    have hr := row_value i z
    rw [H_value,hz] at hr
    have hprod : a*b*c*d ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd
    have hn : q^6*(a*b*c*d)^6 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 6 hq0) (pow_ne_zero 6 hprod)
    apply mul_right_cancel₀ hn
    calc
      _ = q^6*rowVal i q := hr
      _ = _ := by
        change q^6*(q^i.val*(a*d)^(4*i.val)*(b*c)^(16-4*i.val)) =
          ((q*(a*b*c*d))^2*(q*(a*d/(b*c))^4)^((i.val:ℤ)-2))*
            (q^6*(a*b*c*d)^6)
        fin_cases i <;>
          norm_num [_root_.zpow_neg,zpow_natCast,zpow_ofNat,zpow_negSucc,mul_zpow] <;>
          field_simp [ha,hb,hc,hd,hq0] <;> ring
  rw [hD] at h
  simp_rw [hEta] at h
  dsimp only
  change (q*(a*d/(b*c))^4*(1-4*(q*movingLambertSum 1 1 q+
    q*movingLambertSum 14 14 q-q*movingLambertSum 2 2 q-q*movingLambertSum 7 7 q)))^2=_
  let v := q*(a*d/(b*c))^4
  have hv : v ≠ 0 := mul_ne_zero hq0 (pow_ne_zero 4 (div_ne_zero (mul_ne_zero ha hd)
    (mul_ne_zero hb hc)))
  change (v*(1-4*(q*movingLambertSum 1 1 q+q*movingLambertSum 14 14 q-
    q*movingLambertSum 2 2 q-q*movingLambertSum 7 7 q)))^2=
    (q*(a*b*c*d))^2*(1-14*v+19*v^2-14*v^3+v^4)
  change (1-4*(q*movingLambertSum 1 1 q+q*movingLambertSum 14 14 q-
    q*movingLambertSum 2 2 q-q*movingLambertSum 7 7 q))^2=
    ∑ i : Fin 5, (w i:ℂ)*((q*(a*b*c*d))^2*v^((i.val:ℤ)-2)) at h
  norm_num [Fin.sum_univ_succ,w,_root_.zpow_neg,zpow_natCast,zpow_ofNat,zpow_negSucc] at h
  rw [mul_pow,h]
  field_simp [hv] <;> ring

end
end RNotes.PartI.Chapter15.Entry1581Modular


