-- Prove2me | Definitions.hex_fb.hex_ba.Def_RNotes_PartI_Chapter15_Entry_15_9_1_Modular
-- name    : RNotes_PartI_Chapter15_Entry_15_9_1_Modular
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:42:37.104551+00:00
-- url     : https://prove2.me/theorems/fbba0cdd-2cde-51c9-b2c7-0ef209f6ab7a
-- title:
--   Lost Notebook formalization support module PartI.Chapter15.Entry_15_9_1_Modular
-- statement:
--   Support module `RNotes.PartI.Chapter15.Entry_15_9_1_Modular` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 32 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter15.Entry_15_9_1_Modular of the rnote repository at 10f18208.

import Definitions.hex_1a.hex_3b.Def_RNotes_PartI_Chapter15_Entry_15_9_1_EvenEta
import Mathlib.NumberTheory.ModularForms.Derivative

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A Wronskian and a parity norm using only even powers of eta. -/
namespace RNotes.PartI.Chapter15.Entry1591Modular

open UpperHalfPlane Filter Set Function Matrix Matrix.SpecialLinearGroup
open RNotes.PartIII.Chapter06.EtaQuotientModularity
open RNotes.PartI.Chapter15.Entry1591EvenEta
open scoped MatrixGroups ModularForm Topology Manifold Pointwise BigOperators

noncomputable section

abbrev Γ := Gamma0Real 35

def A (τ : ℍ) : ℂ := ModularForm.eta (τ:ℂ)*ModularForm.eta (35*(τ:ℂ))
def B (τ : ℍ) : ℂ := ModularForm.eta (5*(τ:ℂ))*ModularForm.eta (7*(τ:ℂ))

def U : ModularForm Γ 2 := evenModularForm 1 0 0 1 (by decide) (by decide)
def V : ModularForm Γ 2 := evenModularForm 0 1 1 0 (by decide) (by decide)

theorem U_apply (τ : ℍ) : U τ = A τ^2 := by
  unfold U
  rw [evenModularForm_apply]
  simp only [evenMonomial,A,Nat.mul_one,Nat.mul_zero,pow_zero,mul_one,one_mul,mul_pow]

theorem V_apply (τ : ℍ) : V τ = B τ^2 := by
  unfold V
  rw [evenModularForm_apply]
  simp only [evenMonomial,B,Nat.mul_one,Nat.mul_zero,pow_zero,mul_one,one_mul,mul_pow]

abbrev δ := Derivative.normalizedDerivOfComplex

/-- Relate the normalized derivative to the holomorphic cusp function.
This holds for any positive real period, including at a translated cusp. -/
theorem delta_cusp {f : ℍ → ℂ} {h : ℝ}
    (hh : 0<h) (hp : Periodic (f ∘ ofComplex) (h:ℂ))
    (hf : MDiff f) (hb : IsBoundedAtImInfty f) (τ : ℍ) :
    δ f τ = (Function.Periodic.qParam h (τ:ℂ) / (h:ℂ)) *
      deriv (cuspFunction h f) (Function.Periodic.qParam h (τ:ℂ)) := by
  let Q := Function.Periodic.qParam h
  let C := cuspFunction h f
  have hq : HasDerivAt Q ((2*(Real.pi:ℂ)*Complex.I/(h:ℂ))*Q (τ:ℂ)) (τ:ℂ) := by
    have hd : HasDerivAt (fun z : ℂ => (2*(Real.pi:ℂ)*Complex.I/(h:ℂ))*z)
        (2*(Real.pi:ℂ)*Complex.I/(h:ℂ)) (τ:ℂ) := by
      exact hasDerivAt_const_mul (x := (τ:ℂ))
        (2*(Real.pi:ℂ)*Complex.I/(h:ℂ))
    have hh' := hd.cexp
    convert hh' using 1 <;> try rfl
    all_goals first
      | (funext z; unfold Q Function.Periodic.qParam; congr 1 <;> ring)
      | (unfold Q Function.Periodic.qParam;
          rw [show (2*(Real.pi:ℂ)*Complex.I/(h:ℂ))*(τ:ℂ) =
            2*(Real.pi:ℂ)*Complex.I*(τ:ℂ)/(h:ℂ) by ring]; ring)
  have hC : DifferentiableAt ℂ C (Q (τ:ℂ)) :=
    differentiableAt_cuspFunction hh hp hf hb
      (Function.Periodic.norm_qParam_lt_one hh τ.im_pos)
  have hd := hC.hasDerivAt.comp (τ:ℂ) hq
  have he : (C ∘ Q) =ᶠ[𝓝 (τ:ℂ)] (f ∘ ofComplex) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    exact eq_cuspFunction (⟨z,hz⟩ : ℍ) hh.ne' hp |>.trans (by
      simp only [Function.comp_apply,ofComplex_apply_of_im_pos hz])
  have he' := (hd.congr_of_eventuallyEq he.symm).deriv
  change (2*(Real.pi:ℂ)*Complex.I)⁻¹ * deriv (f ∘ ofComplex) (τ:ℂ) =
    Q (τ:ℂ)/(h:ℂ)*deriv C (Q (τ:ℂ))
  rw [he']
  have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hh0 : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  change (2*(Real.pi:ℂ)*Complex.I)⁻¹ *
      (deriv C (Q τ) * (2*(Real.pi:ℂ)*Complex.I/(h:ℂ)*Q τ)) =
    Q τ/(h:ℂ)*deriv C (Q τ)
  field_simp [hpi,hh0,Complex.I_ne_zero] <;> ring

theorem delta_zero_at_infty {f : ℍ → ℂ} {h : ℝ}
    (hh : 0<h) (hp : Periodic (f ∘ ofComplex) (h:ℂ))
    (hf : MDiff f) (hb : IsBoundedAtImInfty f) :
    IsZeroAtImInfty (δ f) := by
  have ha := analyticAt_cuspFunction_zero hh hp hf hb
  have hc : ContinuousAt (deriv (cuspFunction h f)) 0 :=
    ha.deriv.continuousAt
  have hq := qParam_tendsto_atImInfty hh
  have ht := hc.tendsto.comp hq
  have hh' := (hq.div_const (h:ℂ)).mul ht
  have hz : (0:ℂ)/(h:ℂ)*deriv (cuspFunction h f) 0 = 0 := by simp
  rw [hz] at hh'
  change Tendsto (δ f) atImInfty (𝓝 0)
  exact hh'.congr fun τ => (delta_cusp hh hp hf hb τ).symm

def br (f g : ℍ → ℂ) : ℍ → ℂ := f*δ g-g*δ f

theorem br_serre (f g : ℍ → ℂ) :
    br f g = f*Derivative.serreDerivative 2 g-g*Derivative.serreDerivative 2 f := by
  funext τ
  simp only [br,Pi.sub_apply,Pi.mul_apply,Derivative.serreDerivative_apply]
  ring

theorem br_holo {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g) :
    MDiff (br f g) :=
  (hf.mul (Derivative.normalizedDerivOfComplex_mdifferentiable hg)).sub
    (hg.mul (Derivative.normalizedDerivOfComplex_mdifferentiable hf))

theorem br_slash {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g) (γ : SL(2,ℤ)) :
    (br f g ∣[(6:ℤ)] γ) = br (f ∣[(2:ℤ)] γ) (g ∣[(2:ℤ)] γ) := by
  have hsub (p q : ℍ → ℂ) :
      ((p-q) ∣[(6:ℤ)] γ) = (p ∣[(6:ℤ)] γ)-(q ∣[(6:ℤ)] γ) := by
    funext τ
    simp only [ModularForm.SL_slash_apply,Pi.sub_apply,sub_mul]
  have hmul (p q : ℍ → ℂ) :
      ((p*q) ∣[(6:ℤ)] γ) = (p ∣[(2:ℤ)] γ)*(q ∣[(4:ℤ)] γ) :=
    ModularForm.mul_slash_SL2 2 4 γ p q
  have hserre (p : ℍ → ℂ) (hp : MDiff p) :
      (Derivative.serreDerivative 2 p ∣[(4:ℤ)] γ) =
        Derivative.serreDerivative 2 (p ∣[(2:ℤ)] γ) := by
    simpa using
      (Derivative.serreDerivative_slash_equivariant (k := (2:ℤ)) (γ := γ) hp)
  simp only [br_serre,hsub,hmul,hserre f hf,hserre g hg]

private theorem slash_period (F : ModularForm Γ 2) (γ : SL(2,ℤ)) :
    ∃ h : ℝ, 0<h ∧ Periodic (((F : ℍ → ℂ) ∣[(2:ℤ)] γ) ∘ ofComplex) (h:ℂ) := by
  obtain ⟨m,hm,hall⟩ :=
    RNotes.Upstream.SturmGamma0.exists_nat_mem_strictPeriods_conj Γ
  let F' := ModularForm.translate F (Matrix.SpecialLinearGroup.mapGL ℝ γ)
  have hh : (m:ℝ) ∈
      (ConjAct.toConjAct (Matrix.SpecialLinearGroup.mapGL ℝ γ)⁻¹ • Γ).strictPeriods := by
    simpa only [map_inv] using hall γ⁻¹
  refine ⟨m,by exact_mod_cast hm,?_⟩
  have hp := SlashInvariantFormClass.periodic_comp_ofComplex F' hh
  exact hp

private theorem br_bdd (F G : ModularForm Γ 2) (γ : SL(2,ℤ)) :
    IsBoundedAtImInfty (br (F : ℍ → ℂ) (G : ℍ → ℂ) ∣[(6:ℤ)] γ) := by
  let f : ℍ → ℂ := (F : ℍ → ℂ) ∣[(2:ℤ)] γ
  let g : ℍ → ℂ := (G : ℍ → ℂ) ∣[(2:ℤ)] γ
  have hf : MDiff f := F.holo'.slash 2 (γ : GL (Fin 2) ℝ)
  have hg : MDiff g := G.holo'.slash 2 (γ : GL (Fin 2) ℝ)
  have hbf : IsBoundedAtImInfty f := ModularFormClass.bdd_at_infty_slash F γ
  have hbg : IsBoundedAtImInfty g := ModularFormClass.bdd_at_infty_slash G γ
  obtain ⟨h,hh,hp⟩ := slash_period F γ
  obtain ⟨j,hj,hq⟩ := slash_period G γ
  have hdf := (delta_zero_at_infty hh hp hf hbf).isBoundedAtImInfty
  have hdg := (delta_zero_at_infty hj hq hg hbg).isBoundedAtImInfty
  rw [br_slash (f := (F : ℍ → ℂ)) (g := (G : ℍ → ℂ)) F.holo' G.holo' γ]
  change IsBoundedAtImInfty (f*δ g-g*δ f)
  exact (hbf.mul hdg).sub (hbg.mul hdf)

def W : ModularForm Γ 6 where
  toFun := br V U
  slash_action_eq' := by
    intro g hg
    rcases hg with ⟨γ,hγ,rfl⟩
    change (br (V : ℍ → ℂ) (U : ℍ → ℂ) ∣[(6:ℤ)] γ) = br V U
    rw [br_slash (f := (V : ℍ → ℂ)) (g := (U : ℍ → ℂ)) V.holo' U.holo' γ]
    have hv : ((V : ℍ → ℂ) ∣[(2:ℤ)] γ) = V := by
      rw [ModularForm.SL_slash]
      exact V.slash_action_eq' _ ⟨γ,hγ,rfl⟩
    have hu : ((U : ℍ → ℂ) ∣[(2:ℤ)] γ) = U := by
      rw [ModularForm.SL_slash]
      exact U.slash_action_eq' _ ⟨γ,hγ,rfl⟩
    rw [hv,hu]
  holo' := br_holo V.holo' U.holo'
  bdd_at_cusps' := by
    intro c hc
    have hle : Γ ≤ 𝒮ℒ := by
      intro g hg
      rcases hg with ⟨γ,hγ,rfl⟩
      exact ⟨γ,rfl⟩
    apply (OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono hle)).2
    intro γ _
    exact br_bdd V U γ

theorem W_apply (τ : ℍ) : W τ = V τ*δ U τ-U τ*δ V τ := rfl

/-- Degree-six even part of the polynomial in the squared Wronskian. -/
def evenForm (j : Fin 7) : ModularForm Γ 12 :=
  ((U.pow j.val).mul (V.pow (6-j.val))).mcast (by
    have hj : j.val ≤ 6 := by omega
    push_cast [Nat.cast_sub hj]
    omega)

theorem evenForm_apply (j : Fin 7) (τ : ℍ) :
    evenForm j τ = U τ^j.val*V τ^(6-j.val) := by
  simp [evenForm,ModularForm.coe_pow,Pi.pow_apply]

def evenP : ModularForm Γ 12 :=
  evenForm 1 - (6:ℂ) • evenForm 2 - (9:ℂ) • evenForm 3 - (6:ℂ) • evenForm 4 + evenForm 5

def oddForm (j : Fin 6) : ModularForm Γ 10 :=
  ((U.pow j.val).mul (V.pow (5-j.val))).mcast (by
    have hj : j.val ≤ 5 := by omega
    push_cast [Nat.cast_sub hj]
    omega)

theorem oddForm_apply (j : Fin 6) (τ : ℍ) :
    oddForm j τ = U τ^j.val*V τ^(5-j.val) := by
  simp [oddForm,ModularForm.coe_pow,Pi.pow_apply]

def oddP : ModularForm Γ 10 :=
  (-4:ℂ) • oddForm 1 - (4:ℂ) • oddForm 2 + (4:ℂ) • oddForm 3 + (4:ℂ) • oddForm 4

def E : ModularForm Γ 12 :=
  (W.mul W).mcast (by decide : (6:ℤ)+6=12) - (4:ℂ) • evenP
def O : ModularForm Γ 10 := (4:ℂ) • oddP

def residual : ModularForm Γ 24 :=
  (E.mul E).mcast (by decide : (12:ℤ)+12=24) -
    ((U.mul V).mul (O.mul O)).mcast (by decide : (2:ℤ)+2+(10+10)=24)

theorem evenP_apply (τ : ℍ) :
    evenP τ = U τ*V τ^5-6*U τ^2*V τ^4-9*U τ^3*V τ^3-
      6*U τ^4*V τ^2+U τ^5*V τ := by
  norm_num [evenP,evenForm_apply] <;> ring

theorem oddP_apply (τ : ℍ) :
    oddP τ = -4*U τ*V τ^4-4*U τ^2*V τ^3+4*U τ^3*V τ^2+4*U τ^4*V τ := by
  norm_num [oddP,oddForm_apply] <;> ring

theorem E_apply (τ : ℍ) : E τ = W τ^2-4*evenP τ := by
  simp [E,pow_two,ModularForm.coe_mul,Pi.mul_apply] <;> rfl

theorem O_apply (τ : ℍ) : O τ = 4*oddP τ := by simp [O]

theorem residual_apply (τ : ℍ) :
    residual τ = E τ^2-U τ*V τ*O τ^2 := by
  simp [residual,pow_two,ModularForm.coe_mul,Pi.mul_apply] <;> rfl

end
end RNotes.PartI.Chapter15.Entry1591Modular


