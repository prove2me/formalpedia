-- Prove2me | Definitions.hex_0c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RealisesEtaleFCrystalPullbackGalois
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RealisesEtaleFCrystalPullbackGalois
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T11:14:58.319494+00:00
-- url     : https://prove2.me/theorems/0c3b049d-a88b-54f9-a77b-5b659925571e
-- title:
--   Realises Etale FCrystal Pullback Galois
-- statement:
--   Definitions and structural lemmas for Realises Etale FCrystal Pullback Galois, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RealisesEtaleFCrystalPullbackGalois.lean

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_e6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariant
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_00.hex_16.Thm_GlobalTheory_Decompl_Near_add
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_2b.hex_c0.Thm_GlobalTheory_ExpImage_Lifts_add
import Theorems.hex_67.hex_cd.Thm_GlobalTheory_ExpImage_Solv_add
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
import Theorems.hex_da.hex_1b.Thm_GlobalTheory_HWL_TensorWitt_inclW_injective
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_7f.hex_cc.Thm_GlobalTheory_Prism_coe_intToOC
import Theorems.hex_ab.hex_3b.Thm_GlobalTheory_Prism_inclW_injective
import Theorems.hex_9a.hex_71.Thm_P2M_ExtensionAlgebra_Bridge_RingBasics_awayMap_algebraMap__a1e7f1bd96bd
import Theorems.hex_9a.hex_57.Thm_P2M_FrobeniusComplexCoe_Bridge_RingBasics__C_coe_e56a5bd41671
import Theorems.hex_8d.hex_a6.Thm_P2M_FrobeniusMulA_Bridge_RingBasics__A_mul_26e7061a6108
import Theorems.hex_95.hex_d6.Thm_P2M_FrobeniusOneA_Bridge_RingBasics__A_one_be8529a531d9
import Theorems.hex_d0.hex_e8.Thm_P2M_GlobalTheory_MemLoc_SecEx_fontaineTheta_algebraMap__55fa5165a750
import Theorems.hex_fa.hex_6a.Thm_P2M_GlobalTheory_MemLoc_ThetaD__P___bcd366a60bba
import Theorems.hex_17.hex_e7.Thm_P2M_GlobalTheory_MemLoc_ThetaD_fontaineTheta_algebraMap__0a078c09cb0c
import Theorems.hex_d4.hex_7a.Thm_P2M_GlobalTheory_Prism_Delta_map___of_map___51a3f1233256
import Theorems.hex_a6.hex_d6.Thm_P2M_GlobalTheory_RingBasics__A_mul_c42070062ef6
import Theorems.hex_8b.hex_ac.Thm_P2M_GlobalTheory_RingBasics__A_one_1045d462a1a6
import Theorems.hex_1d.hex_69.Thm_P2M_GlobalTheory_RingBasics__C_coe_8a27c7944a94
import Theorems.hex_60.hex_1b.Thm_P2M_GlobalTheory_RingBasics____A_824f057020de
import Theorems.hex_6c.hex_bc.Thm_P2M_GlobalTheory_RingBasics_awayMap_algebraMap__9f6d67525cf6
import Theorems.hex_68.hex_1d.Thm_P2M_ThetaFrobeniusA_Bridge_RingBasics____A_de3a67032ae3
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
namespace GlobalTheory.Prism.PullGal
variable {l : ℕ} [hl : Fact l.Prime]
theorem galW_frobW (g : GQ l) (x : WCb l) : galW l g (frobW l x) = frobW l (galW l g x) := by
  refine WittVector.ext fun n => ?_
  simp [galW, mapAlgEquivW, mapEquivW, frobW, WittVector.map_coeff, frobenius_def, map_pow]
theorem theta_σA_eq_zero (g : GQ l) (a : Ainf l) (ha : Per.θ l a = 0) : Per.θ l (Per.σA g a) = 0 := by
  rw [GlobalTheory.RingBasics.θ_σA, ha, map_zero]
theorem theta_σA_coe (g : GQ l) (a : Ainf l) (x : Om l) (ha : ((Per.θ l a : OC l) : ℂ_[l]) = (x : ℂ_[l])) :
    ((Per.θ l (Per.σA g a) : OC l) : ℂ_[l]) = ((g x : Om l) : ℂ_[l]) := by
  have h := GlobalTheory.MemLoc.ThetaD.θP_σ l g (algebraMap (Per.Ainf l) (Per.AinfP l) a)
  rw [GlobalTheory.RingBasics.awayMap_algebraMap₂, GlobalTheory.MemLoc.ThetaD.fontaineTheta_algebraMap₂, GlobalTheory.MemLoc.ThetaD.fontaineTheta_algebraMap₂] at h
  refine h.trans ?_
  rw [ha, GlobalTheory.RingBasics.σC_coe]
theorem σA_frobenius (g : GQ l) (a : Ainf l) :
    Per.σA g (WittVector.frobenius a) = WittVector.frobenius (Per.σA g a) := by
  apply inclW_injective
  rw [← galW_inclW, ← frobW_inclW, ← frobW_inclW, ← galW_inclW, galW_frobW]
def homTo (K : FinExt l) (g : GQ l) (σ : ↥(OL K) →+* ↥(OL K))
    (hσ : ∀ x, (((σ x : ↥K.1) : Om l)) = g ((x : ↥K.1) : Om l)) :
    Hom (ainfObj K) ((ainfObj K).restrict σ) where
  f := Per.σA g
  f_δ := (ainfObj K).D.map_δ_of_map_φ ((ainfObj K).restrict σ).D ainf_torsionFree _ fun a =>
    σA_frobenius g a
  f_I a ha := theta_σA_eq_zero g a ha
  f_str r a h := by
    have h1 := ((isAinf_ainfObj K).mk_eq_str_iff r a).1 h
    refine ((isAinf_ainfObj K).mk_eq_str_iff (σ r) (Per.σA g a)).2 (Subtype.ext ?_)
    refine (theta_σA_coe g a _ ((congrArg Subtype.val h1).trans (coe_intToOC K r))).trans ?_
    rw [coe_intToOC, hσ]
def homFrom (K : FinExt l) (g : GQ l) (σ : ↥(OL K) →+* ↥(OL K))
    (hσ : ∀ x, (((σ x : ↥K.1) : Om l)) = g ((x : ↥K.1) : Om l)) :
    Hom ((ainfObj K).restrict σ) (ainfObj K) where
  f := Per.σA g⁻¹
  f_δ := ((ainfObj K).restrict σ).D.map_δ_of_map_φ (ainfObj K).D ainf_torsionFree _ fun a =>
    σA_frobenius g⁻¹ a
  f_I a ha := theta_σA_eq_zero g⁻¹ a ha
  f_str r a h := by
    have h1 := ((isAinf_ainfObj K).mk_eq_str_iff (σ r) a).1 h
    refine ((isAinf_ainfObj K).mk_eq_str_iff r (Per.σA g⁻¹ a)).2 (Subtype.ext ?_)
    have h2 : ((Per.θ l a : OC l) : ℂ_[l]) = ((g ((r : ↥K.1) : Om l) : Om l) : ℂ_[l]) :=
      (congrArg Subtype.val h1).trans ((coe_intToOC K (σ r)).trans (by rw [hσ]))
    refine (theta_σA_coe g⁻¹ a _ h2).trans ?_
    rw [coe_intToOC, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
end GlobalTheory.Prism.PullGal
namespace GlobalTheory.Prism.PullGal
variable {l : ℕ} [hl : Fact l.Prime]
section Tensor
variable {T : Type} [AddCommGroup T] [Module ℤ_[l] T]
theorem map_gal_smul (g : GQ l) (r : T →ₗ[ℤ_[l]] T) (c : WCb l) (x : WCb l ⊗[ℤ_[l]] T) :
    TensorProduct.map (galW l g).toLinearMap r (c • x) =
      galW l g c • TensorProduct.map (galW l g).toLinearMap r x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | tmul w t =>
    rw [smul_tmul', TensorProduct.map_tmul, TensorProduct.map_tmul, smul_tmul', smul_eq_mul, smul_eq_mul,
      AlgEquiv.toLinearMap_apply, AlgEquiv.toLinearMap_apply, map_mul]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
end Tensor
end GlobalTheory.Prism.PullGal
namespace GlobalTheory.Prism.PullGal
variable {l : ℕ} [hl : Fact l.Prime]
theorem σA_σA_inv (g : GQ l) (a : Ainf l) : Per.σA g (Per.σA g⁻¹ a) = a := by
  rw [← GlobalTheory.RingBasics.σA_mul, mul_inv_cancel, GlobalTheory.RingBasics.σA_one]
def Tw (τ : WCb l →+* WCb l) (Q : Type) : Type := Q
instance instAddCommGroupTw (τ : WCb l →+* WCb l) (Q : Type) [AddCommGroup Q] : AddCommGroup (Tw τ Q) :=
  ‹AddCommGroup Q›
instance instModuleTw (τ : WCb l →+* WCb l) (Q : Type) [AddCommGroup Q] [Module (WCb l) Q] :
    Module (WCb l) (Tw τ Q) :=
  Module.compHom Q τ
variable {K : FinExt l} {E : FCrys l ↥(OL K)} {T : Type} [AddCommGroup T] [Module ℤ_[l] T]
def pullJ (j : E.M (ainfObj K) →ₛₗ[(inclW l).comp (ainfId K).toRingHom] (WCb l ⊗[ℤ_[l]] T)) (g : GQ l)
    (σ : ↥(OL K) →+* ↥(OL K)) (hσ : ∀ x, (((σ x : ↥K.1) : Om l)) = g ((x : ↥K.1) : Om l))
    (ρg : T ≃ₗ[ℤ_[l]] T) :
    (E.pullback σ).M (ainfObj K) →ₛₗ[(inclW l).comp (ainfId K).toRingHom] (WCb l ⊗[ℤ_[l]] T) where
  toFun y := TensorProduct.map (galW l g).toLinearMap ρg.toLinearMap (j (E.tr (homFrom K g σ hσ) y))
  map_add' y z := by
    have h1 := map_add (E.tr (homFrom K g σ hσ)) y z
    refine (congrArg (fun w => TensorProduct.map (galW l g).toLinearMap ρg.toLinearMap (j w)) h1).trans ?_
    rw [map_add, map_add]
    rfl
  map_smul' a y := by
    have h1 := LinearMap.map_smulₛₗ (E.tr (homFrom K g σ hσ)) a y
    have h2 := LinearMap.map_smulₛₗ j ((homFrom K g σ hσ).f a) (E.tr (homFrom K g σ hσ) y)
    have h3 := map_gal_smul g ρg.toLinearMap (((inclW l).comp (ainfId K).toRingHom) ((homFrom K g σ hσ).f a))
      (j (E.tr (homFrom K g σ hσ) y))
    have h4 : galW l g (((inclW l).comp (ainfId K).toRingHom) ((homFrom K g σ hσ).f a)) =
        ((inclW l).comp (ainfId K).toRingHom) a :=
      (galW_inclW g _).trans (congrArg (inclW l) (σA_σA_inv g a))
    refine (congrArg (fun w => TensorProduct.map (galW l g).toLinearMap ρg.toLinearMap (j w)) h1).trans ?_
    refine (congrArg _ h2).trans ?_
    exact h3.trans (congrArg (· • _) h4)
end GlobalTheory.Prism.PullGal
namespace GlobalTheory.Prism.PullGal
variable {l : ℕ} [hl : Fact l.Prime]
variable {K : FinExt l} {E : FCrys l ↥(OL K)} {T : Type} [AddCommGroup T] [Module ℤ_[l] T]
end GlobalTheory.Prism.PullGal
namespace GlobalTheory.Prism.PullGal
variable {l : ℕ} [hl : Fact l.Prime]
variable {K : FinExt l} {E : FCrys l ↥(OL K)} {T : Type} [AddCommGroup T] [Module ℤ_[l] T]
  {ρ : ↥(GK K) → (T →ₗ[ℤ_[l]] T)}
end GlobalTheory.Prism.PullGal
namespace GlobalTheory.Prism.PullGal
variable {l : ℕ} [hl : Fact l.Prime]
variable {K : FinExt l} {E : FCrys l ↥(OL K)} {T : Type} [AddCommGroup T] [Module ℤ_[l] T]
  {ρ : ↥(GK K) → (T →ₗ[ℤ_[l]] T)}
end GlobalTheory.Prism.PullGal
namespace GlobalTheory.Prism.PullGal
end GlobalTheory.Prism.PullGal


