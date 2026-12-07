-- Prove2me | solution 2 for GlobalTheory.DefiniteMult.exists_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:20:45.569482+00:00
-- url     : https://prove2.me/submissions/d13bfe97-2ac8-4425-8dc4-7604895ecc3f

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_72.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteDimensionalModel
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicitySpaceDefiniteContinuousInvariantEqui
import Definitions.hex_9d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteSmoothIrreducible
import Definitions.hex_c7.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorProductDefiniteUnitaryLocalModelsIrreducib
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_0a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDefiniteOfAllPlus
import Theorems.hex_37.hex_91.Thm_GlobalTheory_DefiniteMult_exists_descend
import Theorems.hex_eb.hex_c0.Thm_GlobalTheory_DefiniteMult_mem_adForms
import Theorems.hex_02.hex_92.Thm_GlobalTheory_DefiniteMult_exists_fin_lift
import Theorems.hex_ec.hex_00.Thm_GlobalTheory_DefiniteMult_real_le
import Theorems.hex_58.hex_14.Thm_GlobalTheory_DefiniteMult_pair_tens
import Theorems.hex_5d.hex_32.Thm_GlobalTheory_DefiniteMult_pair_bijective
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_6d.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_coef
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c1.hex_db.Thm_Formalism_IndefR_Mult_mem_multT
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_88.hex_f2.Thm_GlobalTheory_DefLift_AllPlus_exists_unfr
import Theorems.hex_d2.hex_ca.Thm_GlobalTheory_DefLift_AllPlus_finite_smooth_irreducible
import Theorems.hex_6e.hex_43.Thm_GlobalTheory_DefLift_tensor_irreducible
import Theorems.hex_c4.hex_92.Thm_GlobalTheory_DefiniteEnd_rho_inv_cancel
import Theorems.hex_67.hex_63.Thm_GlobalTheory_multT_cont_left_equiv
import Theorems.hex_a8.hex_7c.Thm_GlobalTheory_mult_value_left_cont_level
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.IndefR.Cx GlobalTheory.DefLift GlobalTheory.Chain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DefiniteMult
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} {M : DSModel V S} {θ : InfFam D} {c : CoefA V}
  {pr : c.W →ₗ[ℂ] SmT M →ₗ[ℂ] ℂ}
variable {β : GL (Fin V.rank) (Lev.EAf D)} {L : LevDat D.host.E ℂ V.rank}
namespace GlobalTheory.DefiniteMult
theorem _root_.solution (hθ : IsInfFam θ) (hp : AllPlus M) (hc : c.Is) (hpr : IsDualPair θ M c pr)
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
