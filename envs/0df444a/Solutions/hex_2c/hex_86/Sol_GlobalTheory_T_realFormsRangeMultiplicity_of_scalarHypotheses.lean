-- Prove2me | solution 1 for GlobalTheory.T.realFormsRangeMultiplicity_of_scalarHypotheses
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:21:51.408992+00:00
-- url     : https://prove2.me/submissions/73377005-f7d5-4bb5-a710-00fd26c17918

import Mathlib
import Definitions.hex_c2.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealFormsRangeMultiplicityOfScalarHypotheses
import Definitions.hex_0e.hex_80.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_StepExactNS
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_a9.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealFormsRangeMultiplicityOfScalarHypothesesStatement
import Theorems.hex_c1.hex_db.Thm_Formalism_IndefR_Mult_mem_multT
import Theorems.hex_3b.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_topGroupHA
import Theorems.hex_88.hex_f2.Thm_GlobalTheory_DefLift_AllPlus_exists_unfr
import Theorems.hex_d2.hex_ca.Thm_GlobalTheory_DefLift_AllPlus_finite_smooth_irreducible
import Theorems.hex_6e.hex_43.Thm_GlobalTheory_DefLift_tensor_irreducible
import Theorems.hex_54.hex_c1.Thm_GlobalTheory_DefiniteEnd_adForms_left
import Theorems.hex_d9.hex_b6.Thm_GlobalTheory_DefiniteEnd_adForms_right
import Theorems.hex_f1.hex_98.Thm_GlobalTheory_DefiniteEnd_coefFun_mul
import Theorems.hex_ed.hex_ae.Thm_GlobalTheory_DefiniteEnd_exists_open_level
import Theorems.hex_12.hex_29.Thm_GlobalTheory_DefiniteEnd_exists_sobCont
import Theorems.hex_4a.hex_44.Thm_GlobalTheory_DefiniteEnd_fin_mul_inf
import Theorems.hex_2c.hex_13.Thm_GlobalTheory_DefiniteEnd_finiteDimensional_model
import Theorems.hex_60.hex_94.Thm_GlobalTheory_DefiniteEnd_isAutFunSm_coefFun
import Theorems.hex_94.hex_3a.Thm_GlobalTheory_DefiniteEnd_isCuspFun_of_definite
import Theorems.hex_c4.hex_92.Thm_GlobalTheory_DefiniteEnd_rho_inv_cancel
import Theorems.hex_b5.hex_73.Thm_GlobalTheory_DefiniteEnd_rho_mul_inv
import Theorems.hex_7e.hex_24.Thm_GlobalTheory_DefiniteMult_adForms_level
import Theorems.hex_bb.hex_44.Thm_GlobalTheory_DefiniteMult_allPlus_parB
import Theorems.hex_37.hex_91.Thm_GlobalTheory_DefiniteMult_exists_descend
import Theorems.hex_02.hex_92.Thm_GlobalTheory_DefiniteMult_exists_fin_lift
import Theorems.hex_40.hex_ad.Thm_GlobalTheory_DefiniteMult_isDefinite_of_allPlus
import Theorems.hex_eb.hex_c0.Thm_GlobalTheory_DefiniteMult_mem_adForms
import Theorems.hex_5d.hex_32.Thm_GlobalTheory_DefiniteMult_pair_bijective
import Theorems.hex_58.hex_14.Thm_GlobalTheory_DefiniteMult_pair_tens
import Theorems.hex_ec.hex_00.Thm_GlobalTheory_DefiniteMult_real_le
import Theorems.hex_b1.hex_dc.Thm_GlobalTheory_DefiniteMult_rho_right_inv
import Theorems.hex_14.hex_5b.Thm_GlobalTheory_PointAtPlaceHom_atTau_mem
import Theorems.hex_67.hex_63.Thm_GlobalTheory_multT_cont_left_equiv
import Theorems.hex_a8.hex_7c.Thm_GlobalTheory_mult_value_left_cont_level
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.IndefR.Cx GlobalTheory.DefLift GlobalTheory.Chain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.DefiniteMult
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} {M : DSModel V S} {θ : InfFam D} {c : CoefA V}
  {pr : c.W →ₗ[ℂ] SmT M →ₗ[ℂ] ℂ}
variable {β : GL (Fin V.rank) (Lev.EAf D)} {L : LevDat D.host.E ℂ V.rank}
theorem exists_form (hθ : IsInfFam θ) (hp : AllPlus M) (hc : c.Is) (hpr : IsDualPair θ M c pr)
    {T : SmT M →ₗ[ℂ] (GA D V → ℂ)} (hT : T ∈ MultT θ M (levS V β (flag1L L)) (levChi V β (flag1L L))) :
    ∃ f ∈ Bridge.AdForms (Bridge.ratF V) c.coef.ρ (levEnv V β L).J (levEnv V β L).χ, c.toMap pr f = T := by
  have m := AllPlus.finite_smooth_irreducible D V S M hp
  obtain ⟨fd, inj, π, hπ, irr⟩ := tensor_irreducible D V S M m hp
  have key := pair_tens hp (fun τ => (m τ).2.1) inj hπ hpr
  have hb := pair_bijective hθ hp hc hpr
  have hE := GlobalTheory.multT_cont_left_equiv D θ V S M π _ _ hp (fun τ => (m τ).2.1) inj hπ T hT
  choose Ψ hΨ using fun h : GA D V => hb.2 (LinearMap.proj h ∘ₗ T)
  replace hΨ : ∀ h x, pr (Ψ h) x = T x h := fun h x => LinearMap.congr_fun (hΨ h) x
  have hlev : ∀ k ∈ levS V β (flag1L L), ∀ x g, T x (g * k) = levChi V β (flag1L L) k * T x g := fun k hk x g => by
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r v =>
      have := (mult_value_left_cont_level θ M _ _ _ ((mem_multT θ M _ _ _).1 hT) v).2.2 k hk g
      rw [map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
      exact congrArg (r * ·) this
    | add x y hx hy => rw [map_add, Pi.add_apply, Pi.add_apply, hx, hy, mul_add]
  let U : Submonoid (GA D V) :=
    { carrier := {a | ∀ h, Ψ (h * a) = c.ρ a⁻¹ (Ψ h)}
      one_mem' := fun h => by rw [mul_one, inv_one, map_one]; rfl
      mul_mem' := fun {a b} ha hb h => by rw [← mul_assoc, hb, ha, mul_inv_rev, map_mul]; rfl }
  obtain ⟨f, hf⟩ := exists_descend (finHom V) c.ρ Ψ fun a ha => real_le hθ U (fun τ g hg h => by
      obtain ⟨u, rfl⟩ := hp.exists_unfr τ hg
      refine hb.1 (LinearMap.ext fun x => ?_)
      rw [← key, hΨ, hΨ, (hE x).2.2]; rfl) ha
  refine ⟨f, mem_adForms (finHom V) (GQ V) (GfC V) (exists_fin_lift V) c.ρ hc.1 _ _ Ψ f hf fun γ hγ g κ hκ hk => ?_,
    LinearMap.ext fun x => funext fun h => ?_⟩
  · have e2 : Ψ (γ * g * κ) = levChi V β (flag1L L) κ • Ψ g := by
      refine hb.1 (LinearMap.ext fun x => ?_)
      rw [map_smul, LinearMap.smul_apply, hΨ, hΨ, hlev κ ⟨hκ, hk⟩, (hE x).2.1 γ hγ, smul_eq_mul]
    exact e2
  · have e := GlobalTheory.DefiniteEnd.rho_inv_cancel (c := c) h⁻¹ (Ψ h)
    rw [inv_inv] at e
    exact (congrArg (fun w => pr w x) ((congrArg (c.ρ h⁻¹) (hf h)).trans e)).trans (hΨ h x)
end GlobalTheory.DefiniteMult
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.IndefR.Cx GlobalTheory.Chain
open NumberField Matrix
open scoped TensorProduct ContDiff Topology ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.DefiniteEnd
variable {D : D7}
section Coef
variable {V : HSp D} (c : CoefA V) {θ : InfFam D}
variable {c}
variable {F : GA D V → c.W}
theorem isAutFun_coefFun (hc : c.Is) {β : GL (Fin V.rank) (Formalism.IndefR.Lev.EAf D)}
    {L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank} {f : Bridge.Gf V → c.W}
    (hf : f ∈ Bridge.AdForms (Bridge.ratF V) c.coef.ρ (levEnv V β L).J (levEnv V β L).χ) (ℓ : c.W →L[ℂ] ℂ) :
    IsAutFun V (coefFun c (fun g => f ((finHom V).rangeRestrict g)) ℓ) := by
  haveI := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.topGroupHA D.sp.cm.sig V.gram
  obtain ⟨U, hU, hJ⟩ := exists_open_level V β L
  have hr : ∀ g, ∀ k ∈ U, f ((finHom V).rangeRestrict (g * k)) = f ((finHom V).rangeRestrict g) := by
    intro g k hk
    obtain ⟨h1, h2⟩ := hJ k hk
    rw [map_mul (finHom V).rangeRestrict]
    exact adForms_right hf _ h1 h2
  refine ⟨fun γ hγ g => ?_, ⟨U, hU, fun k hk hk' g => ?_⟩, continuous_iff_continuousAt.2 fun g₀ => ?_⟩
  · show ℓ (c.ρ (γ * g)⁻¹ (f ((finHom V).rangeRestrict (γ * g)))) = ℓ (c.ρ g⁻¹ (f ((finHom V).rangeRestrict g)))
    have e : f ((finHom V).rangeRestrict (γ * g)) = c.ρ γ (f ((finHom V).rangeRestrict g)) := by
      rw [map_mul (finHom V).rangeRestrict]; exact adForms_left hf ⟨γ, hγ⟩ _
    exact congrArg ℓ ((congrArg (c.ρ (γ * g)⁻¹) e).trans (rho_mul_inv γ g _))
  · show ℓ (c.ρ (g * k)⁻¹ (f ((finHom V).rangeRestrict (g * k)))) = ℓ (c.ρ g⁻¹ (f ((finHom V).rangeRestrict g)))
    have e : c.ρ (g * k)⁻¹ = c.ρ g⁻¹ := by
      rw [_root_.mul_inv_rev, map_mul c.ρ, hc.1 _ (inv_mem hk'), one_mul]
    exact congrArg ℓ ((congrArg (c.ρ (g * k)⁻¹) (hr g k hk)).trans (LinearMap.congr_fun e _))
  · have h1 : Continuous fun g : GA D V => ℓ (c.ρ g⁻¹ (f ((finHom V).rangeRestrict g₀))) :=
      ℓ.continuous.comp ((hc.2.2.1 _).comp continuous_inv)
    refine h1.continuousAt.congr ?_
    have h2 : (fun g : GA D V => g₀⁻¹ * g) ⁻¹' U ∈ 𝓝 g₀ :=
      (hU.preimage (continuous_const.mul continuous_id)).mem_nhds (by
        show g₀⁻¹ * g₀ ∈ U
        rw [inv_mul_cancel]; exact one_mem _)
    refine Filter.mem_of_superset h2 fun g hg => ?_
    show ℓ (c.ρ g⁻¹ (f ((finHom V).rangeRestrict g₀))) = ℓ (c.ρ g⁻¹ (f ((finHom V).rangeRestrict g)))
    have e : f ((finHom V).rangeRestrict g) = f ((finHom V).rangeRestrict g₀) :=
      (congrArg (fun x => f ((finHom V).rangeRestrict x)) (mul_inv_cancel_left g₀ g)).symm.trans (hr g₀ (g₀⁻¹ * g) hg)
    exact congrArg (fun w => ℓ (c.ρ g⁻¹ w)) e.symm
end Coef
end GlobalTheory.DefiniteEnd
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.IndefR.Cx GlobalTheory.Chain
open NumberField Matrix
open scoped TensorProduct ContDiff Topology ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.DefiniteEnd
variable {D : D7}
section Coef
variable {V : HSp D} (c : CoefA V) {θ : InfFam D}
variable {c}
variable {F : GA D V → c.W}
theorem isMultMap_toMap (hθ : IsInfFam θ) (hs : V.SigOK) (hd : V.IsDefinite) {S : D.what₂.Tau → SPar} (M : DSModel V S)
    (hc : c.Is) {pr : c.W →ₗ[ℂ] SmT M →ₗ[ℂ] ℂ} (hpr : IsDualPair θ M c pr)
    {β : GL (Fin V.rank) (Formalism.IndefR.Lev.EAf D)} {L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank} {f : Bridge.Gf V → c.W}
    (hf : f ∈ Bridge.AdForms (Bridge.ratF V) c.coef.ρ (levEnv V β L).J (levEnv V β L).χ) :
    IsMultMap θ M ∅ 1 (PiTensorProduct.lift.symm (c.toMap pr f)) := by
  classical
  have e : ∀ v : M.Vec, PiTensorProduct.lift.symm (c.toMap pr f) v =
      coefFun c (fun g => f ((finHom V).rangeRestrict g))
        (LinearMap.toContinuousLinearMap (pr.flip (PiTensorProduct.tprod ℂ v))) := fun v => rfl
  refine ⟨fun v => ?_, fun v => isCuspFun_of_definite hs hd _, fun v k hk => absurd hk (Set.notMem_empty k),
    fun τ g hg v w hw => ?_, fun τ v x => ?_⟩
  · rw [e]
    exact isAutFunSm_coefFun hθ hc (fin_mul_inf f) _ (isAutFun_coefFun hc hf _)
  · funext h
    rw [e, e, rTr, coefFun_mul c (fin_mul_inf f) _ h (GlobalTheory.PointAtPlaceHom.atTau_mem V τ g)]
    have := hpr.2 τ g hg (c.ρ (atTau θ V τ g)⁻¹ (c.ρ h⁻¹ (f ((finHom V).rangeRestrict h)))) v w hw
    rw [rho_inv_cancel] at this
    exact this
  · haveI := finiteDimensional_model hs hd M τ
    exact exists_sobCont M τ _ v x
end Coef
end GlobalTheory.DefiniteEnd
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.IndefR.Cx GlobalTheory.DefLift GlobalTheory.Chain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.DefiniteMult
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} {M : DSModel V S} {θ : InfFam D} {c : CoefA V}
  {pr : c.W →ₗ[ℂ] SmT M →ₗ[ℂ] ℂ}
variable {β : GL (Fin V.rank) (Lev.EAf D)} {L : LevDat D.host.E ℂ V.rank}
theorem toMap_mem (hθ : IsInfFam θ) (hs : V.SigOK) (hp : AllPlus M) (hc : c.Is) (hpr : IsDualPair θ M c pr)
    {f : Bridge.Gf V → c.W} (hf : f ∈ Bridge.AdForms (Bridge.ratF V) c.coef.ρ (levEnv V β L).J (levEnv V β L).χ) :
    c.toMap pr f ∈ MultT θ M (levS V β (flag1L L)) (levChi V β (flag1L L)) := by
  have h := GlobalTheory.DefiniteEnd.isMultMap_toMap hθ hs (isDefinite_of_allPlus hs hp) M hc hpr hf
  refine (mem_multT θ M _ _ _).2 (Submodule.subset_span ⟨h.aut, h.cusp, fun v k hk g => ?_, h.equiv, h.cont⟩)
  have e : f ((finHom V).rangeRestrict (g * k)) = levChi V β (flag1L L) k • f ((finHom V).rangeRestrict g) :=
    (congrArg f (map_mul (finHom V).rangeRestrict g k)).trans (adForms_level hf _ ⟨(finHom V).rangeRestrict k, hk.2⟩)
  have e2 : c.ext f (g * k) = levChi V β (flag1L L) k • c.ext f g :=
    ((congrArg (c.ρ (g * k)⁻¹) e).trans (LinearMap.congr_fun (rho_right_inv c.ρ g (hc.1 _ (inv_mem hk.1))) _)).trans
      (map_smul _ _ _)
  exact (congrArg (fun w => pr w (PiTensorProduct.tprod ℂ v)) e2).trans (LinearMap.congr_fun (map_smul pr _ _) _)
end GlobalTheory.DefiniteMult
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.IndefR.Cx GlobalTheory.DefLift GlobalTheory.Chain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.DefiniteMult
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} {M : DSModel V S} {θ : InfFam D} {c : CoefA V}
  {pr : c.W →ₗ[ℂ] SmT M →ₗ[ℂ] ℂ}
variable {β : GL (Fin V.rank) (Lev.EAf D)} {L : LevDat D.host.E ℂ V.rank}
theorem map_adForms (hθ : IsInfFam θ) (hs : V.SigOK) (hp : AllPlus M) (hc : c.Is) (hpr : IsDualPair θ M c pr) :
    (Bridge.AdForms (Bridge.ratF V) c.coef.ρ (levEnv V β L).J (levEnv V β L).χ).map (c.toMap pr) =
      MultT θ M (levS V β (flag1L L)) (levChi V β (flag1L L)) :=
  le_antisymm (by rintro _ ⟨f, hf, rfl⟩; exact toMap_mem hθ hs hp hc hpr hf) fun _ hT => exists_form hθ hp hc hpr hT
end GlobalTheory.DefiniteMult
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.IndefR.Cx GlobalTheory.DefLift GlobalTheory.Chain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.DefiniteMult
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} {M : DSModel V S} {θ : InfFam D} {c : CoefA V}
  {pr : c.W →ₗ[ℂ] SmT M →ₗ[ℂ] ℂ}
variable {β : GL (Fin V.rank) (Lev.EAf D)} {L : LevDat D.host.E ℂ V.rank}
section Real
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
theorem range_top (hθ : R.models_inf) (hc : R.models_cX) (hpr : R.models_prX) (hH : R.models_HX) (t : T) :
    LinearMap.range (R.cX.toMap R.prX ∘ₗ (R.HX t).e) =
      MultT R.θ R.MX (levS _ R.βX (R.datXt t)) (levChi _ R.βX (R.datXt t)) := by
  have e : flag1L (R.datXt t) = R.datXt t := rfl
  have h := map_adForms (β := R.βX) (L := R.datXt t) hθ D.sp.X'_sig (allPlus_parB _ (Nat.sub_le _ _) _) hc hpr
  rw [e] at h
  exact (LinearMap.range_comp _ _).trans ((congrArg (Submodule.map _) (hH t).2.1).trans h)
end Real
end GlobalTheory.DefiniteMult
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto GlobalTheory.ChainTw
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (SplitProj IsProjAt IsIdemOf LiftsChar rdA grpCo frCo gAt)
open GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection (Blocks parahoric datum)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.LiftRows (Given)
namespace GlobalTheory.ChainTw
theorem rangeX_of_given : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), Given R F → RangeX R := by
  intro D G _ _ Pl0 T A Ks _ _ _ R F hG t
  have hm := hG.core.models
  exact GlobalTheory.DefiniteMult.range_top R hm.inf hm.cX hm.prX hm.HX t
end GlobalTheory.ChainTw
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto GlobalTheory.ChainTw
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (SplitProj IsProjAt IsIdemOf LiftsChar rdA grpCo frCo gAt)
open GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection (Blocks parahoric datum)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.LiftRows (Given)
set_option maxHeartbeats 1000000
theorem solution : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), Given R F → RangeX R := by
  first | exact @GlobalTheory.ChainTw.rangeX_of_given | exact GlobalTheory.ChainTw.rangeX_of_given | (intros; apply GlobalTheory.ChainTw.rangeX_of_given <;> assumption)
