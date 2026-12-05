-- Prove2me | solution 1 for GlobalTheory.T.exists_weilDatum_powers_unramifiedEtaTilde
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:31:16.708791+00:00
-- url     : https://prove2.me/submissions/42809acf-e2e7-46e1-90a9-cd9358231ab9

import Mathlib
import Definitions.hex_43.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumPowersUnramifiedEtaTilde
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_94.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumPowersUnramifiedEtaTildeStatement
import Theorems.hex_44.hex_56.Thm_Formalism_BasicNotions_Host_sqrtMinusD_sq
import Theorems.hex_2c.hex_eb.Thm_GlobalTheory_DualPairCheck_star_purely_imaginary_eq_neg
import Theorems.hex_54.hex_05.Thm_GlobalTheory_DualSwap_actO_tr
import Theorems.hex_f4.hex_84.Thm_GlobalTheory_DualSwap_cartan_tr
import Theorems.hex_30.hex_34.Thm_GlobalTheory_DualSwap_continuous_dualG
import Theorems.hex_15.hex_97.Thm_GlobalTheory_DualSwap_continuous_tr
import Theorems.hex_3c.hex_06.Thm_GlobalTheory_DualSwap_dRho_tr
import Theorems.hex_10.hex_da.Thm_GlobalTheory_DualSwap_detPlus_tr
import Theorems.hex_98.hex_f3.Thm_GlobalTheory_DualSwap_det_inv_at
import Theorems.hex_91.hex_3f.Thm_GlobalTheory_DualSwap_dualG_mem_GfC
import Theorems.hex_38.hex_80.Thm_GlobalTheory_DualSwap_dualG_mem_GinfC
import Theorems.hex_3c.hex_99.Thm_GlobalTheory_DualSwap_dualSp_selfDual
import Theorems.hex_58.hex_e1.Thm_GlobalTheory_DualSwap_exists_dualG_of_GQ
import Theorems.hex_34.hex_5c.Thm_GlobalTheory_DualSwap_mem_latO_tr
import Theorems.hex_ee.hex_93.Thm_GlobalTheory_DualSwap_supp_inv
import Theorems.hex_e1.hex_0d.Thm_GlobalTheory_DualSwap_swapOm_apply
import Theorems.hex_03.hex_2d.Thm_GlobalTheory_DualSwap_symplOH_tr
import Theorems.hex_52.hex_f2.Thm_GlobalTheory_DualSwap_theta_trF
import Theorems.hex_a7.hex_d3.Thm_GlobalTheory_DualSwap_trF_heis
import Theorems.hex_8d.hex_37.Thm_GlobalTheory_DualSwap_trF_trF
import Theorems.hex_40.hex_e9.Thm_GlobalTheory_FinTranslate_isTheta_heisO_fin
import Theorems.hex_2e.hex_77.Thm_GlobalTheory_FinWeil_exists_goodNorm
import Theorems.hex_7b.hex_c4.Thm_GlobalTheory_FinWeilO_exists_extend
import Theorems.hex_d1.hex_ba.Thm_GlobalTheory_FinWeilO_exists_isFinWeil
import Theorems.hex_b8.hex_2e.Thm_GlobalTheory_FinWeilO_exists_isLatRep
import Theorems.hex_12.hex_89.Thm_GlobalTheory_FinWeilO_fin_smul_fin
import Theorems.hex_86.hex_5a.Thm_GlobalTheory_FinWeilO_mt_mul_inv
import Theorems.hex_02.hex_02.Thm_GlobalTheory_FinWeilO_real_smul_real
import Theorems.hex_56.hex_c6.Thm_GlobalTheory_FockCompare_comp_incA
import Theorems.hex_d0.hex_5c.Thm_GlobalTheory_HeisThetaLaws_heis_theta_laws
import Theorems.hex_20.hex_81.Thm_GlobalTheory_LatVac_gram_det_isUnit
import Theorems.hex_ae.hex_94.Thm_GlobalTheory_LatVac_gram_star
import Theorems.hex_99.hex_3e.Thm_GlobalTheory_Mem_ThetaNonzero_exists_isCartanInv
import Theorems.hex_1c.hex_bd.Thm_GlobalTheory_RatAut_IsRat_mem
import Theorems.hex_cd.hex_c4.Thm_GlobalTheory_RatAut_IsRat_mul
import Theorems.hex_f0.hex_91.Thm_GlobalTheory_RatAut_IsRat_unitary
import Theorems.hex_b5.hex_d0.Thm_GlobalTheory_RatAut_act_mul
import Theorems.hex_65.hex_10.Thm_GlobalTheory_RatAut_act_one
import Theorems.hex_de.hex_8b.Thm_GlobalTheory_RatAut_compAt_fin
import Theorems.hex_c9.hex_fd.Thm_GlobalTheory_RatAut_compAt_mul
import Theorems.hex_e1.hex_79.Thm_GlobalTheory_RatAut_det_sandw
import Theorems.hex_29.hex_e1.Thm_GlobalTheory_RatAut_det_sandw_sub_one
import Theorems.hex_61.hex_82.Thm_GlobalTheory_RatAut_det_unitary_sub_one
import Theorems.hex_02.hex_f9.Thm_GlobalTheory_RatAut_exists_cartan_refl
import Theorems.hex_65.hex_f0.Thm_GlobalTheory_RatAut_exists_isHalfIdem
import Theorems.hex_6e.hex_e4.Thm_GlobalTheory_RatAut_exists_isRat
import Theorems.hex_22.hex_84.Thm_GlobalTheory_RatAut_exists_of_unitary
import Theorems.hex_04.hex_6d.Thm_GlobalTheory_RatAut_exists_parts
import Theorems.hex_7d.hex_eb.Thm_GlobalTheory_RatAut_exists_phi
import Theorems.hex_6a.hex_bc.Thm_GlobalTheory_RatAut_exists_transversal
import Theorems.hex_6e.hex_e3.Thm_GlobalTheory_RatAut_finRat_sandw
import Theorems.hex_cd.hex_63.Thm_GlobalTheory_RatAut_final_algebra
import Theorems.hex_e9.hex_fe.Thm_GlobalTheory_RatAut_finite_det_smul_sub_one
import Theorems.hex_4f.hex_8b.Thm_GlobalTheory_RatAut_gauss_isometry
import Theorems.hex_97.hex_d3.Thm_GlobalTheory_RatAut_hecke_pow
import Theorems.hex_d8.hex_9b.Thm_GlobalTheory_RatAut_infinite_norm_one
import Theorems.hex_40.hex_50.Thm_GlobalTheory_RatAut_isHeis_gamQ
import Theorems.hex_86.hex_08.Thm_GlobalTheory_RatAut_isRat_one
import Theorems.hex_1c.hex_ce.Thm_GlobalTheory_RatAut_kronecker_unitary
import Theorems.hex_6a.hex_bf.Thm_GlobalTheory_RatAut_map_tau_unitary
import Theorems.hex_44.hex_67.Thm_GlobalTheory_RatAut_of_oi_comm
import Theorems.hex_0c.hex_5d.Thm_GlobalTheory_RatAut_oi_vac
import Theorems.hex_b6.hex_89.Thm_GlobalTheory_RatAut_phase_identity
import Theorems.hex_6b.hex_87.Thm_GlobalTheory_RatAut_subst_apply
import Theorems.hex_4c.hex_84.Thm_GlobalTheory_RatAut_subst_mul
import Theorems.hex_da.hex_d8.Thm_GlobalTheory_RatAut_subst_one
import Theorems.hex_04.hex_a4.Thm_GlobalTheory_RealWeil_exists_isInfWeil
import Theorems.hex_72.hex_f5.Thm_GlobalTheory_SmoothForms_RealPts_gramAt_herm
import Theorems.hex_13.hex_c6.Thm_GlobalTheory_SmoothForms_RealPts_gramAt_unit
import Theorems.hex_fa.hex_31.Thm_GlobalTheory_SplitIdem_star_eq_conj
import Theorems.hex_27.hex_14.Thm_GlobalTheory_SplitScalar_heisO_add_of_orth
import Theorems.hex_27.hex_ba.Thm_GlobalTheory_SplitScalar_symplO_real_fin
import Theorems.hex_7b.hex_c1.Thm_GlobalTheory_T_etaTildeHeckeChar_split_mul_sign_of_norm_formula
import Theorems.hex_e1.hex_a2.Thm_GlobalTheory_T_finiteWeilRep_eq_latticeIntertwiner_mul_character
import Theorems.hex_66.hex_b4.Thm_GlobalTheory_T_integral_gaussian_real_isometry_no_fixed
import Theorems.hex_02.hex_79.Thm_GlobalTheory_T_rationalIsometry_vacuumScalar_gaussSum_integral
import Theorems.hex_15.hex_7d.Thm_GlobalTheory_T_rational_lattice_selfDual_fg_full_index
import Theorems.hex_10.hex_8e.Thm_GlobalTheory_T_rational_substitution_theta_heisenberg_unitary
import Theorems.hex_f7.hex_5f.Thm_GlobalTheory_T_relIndex_map_nsmul_comap_eq_abs_norm_pow_mul_det
import Theorems.hex_c7.hex_a7.Thm_GlobalTheory_T_schurLemma_thetaFunctions_orientedPair
import Theorems.hex_e0.hex_3a.Thm_GlobalTheory_T_symplecticForm_unitaryPairAction
import Theorems.hex_9e.hex_f8.Thm_GlobalTheory_UnRep_ReflGen_isUnE_prod
import Theorems.hex_56.hex_21.Thm_GlobalTheory_UnRep_ReflLaws_refl_laws
import Theorems.hex_22.hex_7c.Thm_GlobalTheory_UnRep_isUnE_eq_prod_refl
import Theorems.hex_bb.hex_2e.Thm_GlobalTheory_VacuumO_exists_ne_zero
import Theorems.hex_b8.hex_7f.Thm_GlobalTheory_WeilProduct_actO_mul
import Theorems.hex_0f.hex_0d.Thm_GlobalTheory_WeilProduct_eventually_smul
import Theorems.hex_8a.hex_36.Thm_GlobalTheory_WeilProduct_exists_parts
import Theorems.hex_ab.hex_27.Thm_GlobalTheory_WeilProduct_fin_inf_comm
import Theorems.hex_1a.hex_87.Thm_GlobalTheory_WeilProduct_infPart_placeIdem
import Theorems.hex_cc.hex_78.Thm_GlobalTheory_WeilProduct_isHeckeChar_pow
import Theorems.hex_7b.hex_4b.Thm_GlobalTheory_WeilProduct_mem_GfC_of_supp
import Theorems.hex_50.hex_4e.Thm_GlobalTheory_WeilProduct_mem_GfC_of_suppAt
import Theorems.hex_5d.hex_e6.Thm_GlobalTheory_WeilProduct_resEta_pow
import Theorems.hex_ef.hex_b4.Thm_GlobalTheory_WeilVacMove_isTheta_heisO_real
import Theorems.hex_e7.hex_aa.Thm_P2M_GlobalTheory_DualSwap_trF_heis__e541a9313c3f
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.DualSwap
variable {D : D7}
variable (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
  (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT)
theorem theta_trF' {f : WO S T → ℂ} (h : IsThetaFunO ψ S T f) :
    IsThetaFunO ψ (dualSp T ΛT hT) (dualSp S ΛS hS) (trF f) where
  quasi γ w := by
    have := h.quasi γᵀ wᵀ
    rw [← symplOH_tr S T ΛS ΛT hS hT] at this
    exact this
  level := by
    obtain ⟨U, hU, hU'⟩ := h.level
    refine ⟨U.comap trA, hU.preimage continuous_tr, fun u hu hu' => ?_⟩
    have := congrArg trF (hU' uᵀ hu (congrArg Matrix.transpose hu'))
    rwa [trF_heis' ψ S T ΛS ΛT hS hT] at this
  cont := h.cont.comp continuous_tr
  smooth k L hL hL' w := h.smooth k (trA.comp L) (continuous_tr.comp hL) (fun t => congrArg Matrix.transpose (hL' t)) wᵀ
end GlobalTheory.DualSwap
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.DualSwap
variable {D : D7}
variable (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
  (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT)
theorem swap_unitary {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} (h : IsUnitaryOnTheta ψ S T om) :
    IsUnitaryOnTheta ψ (dualSp T ΛT hT) (dualSp S ΛS hS) (swapOm S T ΛS ΛT hS hT om) where
  pres p f hf := theta_trF' ψ S T ΛS ΛT hS hT (h.pres _ _ (theta_trF ψ S T ΛS ΛT hS hT hf))
  cont f hf w := (h.cont _ (theta_trF ψ S T ΛS ΛT hS hT hf) wᵀ).comp
    (((continuous_dualG S ΛS hS).comp continuous_snd).prodMk ((continuous_dualG T ΛT hT).comp continuous_fst))
  unit μ 𝓕 hμ h𝓕 p f hf := by
    have : IsTopologicalRing (AE D) := IsModuleTopology.isTopologicalRing (AF D.host.F) (AE D)
    have : IsTopologicalAddGroup (AE D) := IsTopologicalRing.to_topologicalAddGroup
    have : IsTopologicalAddGroup (WO S T) := Pi.topologicalAddGroup
    have : IsTopologicalAddGroup (WO (dualSp T ΛT hT) (dualSp S ΛS hS)) := Pi.topologicalAddGroup
    have : BorelSpace (WO S T) := ⟨rfl⟩
    have : BorelSpace (WO (dualSp T ΛT hT) (dualSp S ΛS hS)) := ⟨rfl⟩
    let e : WO (dualSp T ΛT hT) (dualSp S ΛS hS) ≃ₜ+ WO S T :=
      { toFun := fun x => xᵀ, invFun := fun x => xᵀ, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl, continuous_toFun := continuous_tr, continuous_invFun := continuous_tr }
    let m : WO (dualSp T ΛT hT) (dualSp S ΛS hS) ≃ᵐ WO S T := e.toHomeomorph.toMeasurableEquiv
    have hH : (μ.map m).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
    have hp : MeasurePreserving m.symm (μ.map m) μ := (m.measurable.measurePreserving μ).symm m
    have hF : IsAddFundamentalDomain (ratL T S) (m.symm ⁻¹' 𝓕) (μ.map m) := by
      refine h𝓕.preimage_of_equiv hp.quasiMeasurePreserving
        (e := fun γ => (⟨γ.1ᵀ, by obtain ⟨γ, δ, rfl⟩ := γ; exact ⟨δᵀ, rfl⟩⟩ : ratL T S)) ?_ fun γ x => rfl
      constructor
      · intro a b hab
        exact Subtype.ext (congrArg Matrix.transpose (congrArg Subtype.val hab))
      · rintro ⟨_, δ, rfl⟩
        exact ⟨⟨_, δᵀ, rfl⟩, rfl⟩
    have key := h.unit (μ.map m) _ hH hF (dualG S ΛS hS p.2, dualG T ΛT hT p.1) _ (theta_trF ψ S T ΛS ΛT hS hT hf)
    have e1 := hp.setLIntegral_comp_preimage_emb m.symm.measurableEmbedding
      (fun w => ‖swapOm S T ΛS ΛT hS hT om p f w‖ₑ ^ 2) 𝓕
    have e2 := hp.setLIntegral_comp_preimage_emb m.symm.measurableEmbedding (fun w => ‖f w‖ₑ ^ 2) 𝓕
    exact e1.symm.trans (key.trans e2)
end GlobalTheory.DualSwap
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.DualSwap
variable {D : D7}
variable (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
  (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT)
theorem swap_fin {χS χT : (AE D)ˣ →* Circle} {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
    (h : IsFinWeil ψ S T ΛS ΛT χS χT om) :
    IsFinWeil ψ (dualSp T ΛT hT) (dualSp S ΛS hS) (formLat T.gram ΛT) (formLat S.gram ΛS) χT χS
      (swapOm S T ΛS ΛT hS hT om) where
  toIsUnitaryOnTheta := swap_unitary ψ S T ΛS ΛT hS hT h.toIsUnitaryOnTheta
  triv g hg k hk f hf := by
    rw [swapOm_apply, h.triv _ (dualG_mem_GinfC S ΛS hS hk) _ (dualG_mem_GinfC T ΛT hT hg) _
      (theta_trF ψ S T ΛS ΛT hS hT hf), trF_trF]
  Heisenberg₂ g hg k hk w f hf := by
    rw [swapOm_apply, swapOm_apply, trF_heis, h.Heisenberg₂ _ (dualG_mem_GfC S ΛS hS hk) _ (dualG_mem_GfC T ΛT hT hg) _ _
      (theta_trF ψ S T ΛS ΛT hS hT hf), trF_heis' ψ S T ΛS ΛT hS hT, actO_tr, Matrix.transpose_transpose]
  split e he g k hg hk x y hx hy := by
    obtain ⟨r, hr, H⟩ := h.split e he (dualG S ΛS hS k) (dualG T ΛT hT g)
      (supp_inv _ (matHom (dualSp S ΛS hS) k) hk) (supp_inv _ (matHom (dualSp T ΛT hT) g) hg) y⁻¹ x⁻¹
      (det_inv_at he.1 (matHom (dualSp S ΛS hS) k) y hy) (det_inv_at he.1 (matHom (dualSp T ΛT hT) g) x hx)
    refine ⟨r, hr, fun ℓ hℓ f hf => ?_⟩
    have := H (ℓ ∘ₗ (trF : (WO S T → ℂ) ≃ₗ[ℂ] _).toLinearMap) (fun u hu f hf => by
      change ℓ (trF (heisO ψ S T u f)) = ℓ (trF f)
      rw [trF_heis' ψ S T ΛS ΛT hS hT]
      exact hℓ _ (fun i j => hu j i) _ (theta_trF' ψ S T ΛS ΛT hS hT hf)) _ (theta_trF ψ S T ΛS ΛT hS hT hf)
    have e1 : splitFacO χS χT y⁻¹ x⁻¹ = splitFacO χT χS x y := by
      rw [splitFacO, splitFacO, map_inv, map_inv, inv_inv, mul_comm]
    rw [e1] at this
    exact this
  inert v ε hv g k hg hk hL f hf hfix := by
    have := h.inert v ε hv (dualG S ΛS hS k) (dualG T ΛT hT g)
      (supp_inv _ (matHom (dualSp S ΛS hS) k) hk) (supp_inv _ (matHom (dualSp T ΛT hT) g) hg)
      (fun u => by
        have h1 := hL uᵀ
        rw [mem_latO_tr, mem_latO_tr, ← actO_tr] at h1
        exact h1)
      _ (theta_trF ψ S T ΛS ΛT hS hT hf) (fun u hu => by
        have h1 := congrArg trF (hfix uᵀ ((mem_latO_tr S T ΛS ΛT hS hT _ _).2 hu))
        rw [trF_heis] at h1
        exact h1)
    rw [swapOm_apply, this, trF_trF]
end GlobalTheory.DualSwap
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.DualSwap
section Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end Lat
end GlobalTheory.DualSwap
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.DualSwap
variable {D : D7}
variable (S : HSp D) (Λ : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (hΛ : IsSelfDualC S Λ)
end GlobalTheory.DualSwap
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.DualSwap
variable {D : D7}
variable (S : HSp D) (Λ : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (hΛ : IsSelfDualC S Λ)
end GlobalTheory.DualSwap
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.DualSwap
variable {D : D7}
variable (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
  (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT)
theorem swap_inf {θ : InfFam D} (hθ : IsInfFam θ) {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
    (h : IsInfWeil ψ θ S T om) :
    IsInfWeil ψ θ (dualSp T ΛT hT) (dualSp S ΛS hS) (swapOm S T ΛS ΛT hS hT om) where
  toIsUnitaryOnTheta := swap_unitary ψ S T ΛS ΛT hS hT h.toIsUnitaryOnTheta
  triv g hg k hk f hf := by
    rw [swapOm_apply, h.triv _ (dualG_mem_GfC S ΛS hS hk) _ (dualG_mem_GfC T ΛT hT hg) _
      (theta_trF ψ S T ΛS ΛT hS hT hf), trF_trF]
  Heisenberg₂ g hg k hk w f hf := by
    rw [swapOm_apply, swapOm_apply, trF_heis, h.Heisenberg₂ _ (dualG_mem_GinfC S ΛS hS hk) _ (dualG_mem_GinfC T ΛT hT hg) _ _
      (theta_trF ψ S T ΛS ΛT hS hT hf), trF_heis' ψ S T ΛS ΛT hS hT, actO_tr, Matrix.transpose_transpose]
  vac sT sS hsT hsS g hg k hk cg ck f hf hv := by
    have gS : ∀ τ, (gramAt D (dualSp S ΛS hS) τ)ᵀ * gramAt D S τ = 1 := fun τ => by
      rw [gramAt, gramAt, ← Matrix.transpose_map, ← Matrix.map_mul, gram_dual_mul,
        Matrix.map_one _ (map_zero _) (map_one _)]
    have gT : ∀ τ, (gramAt D (dualSp T ΛT hT) τ)ᵀ * gramAt D T τ = 1 := fun τ => by
      rw [gramAt, gramAt, ← Matrix.transpose_map, ← Matrix.map_mul, gram_dual_mul,
        Matrix.map_one _ (map_zero _) (map_one _)]
    have comm : ∀ (V : HSp D) (τ : D.what₂.Tau) (s : Matrix (Fin V.rank) (Fin V.rank) ℂ) (a : GA D V),
        s * compAt θ τ (Formalism.L2.Theta.mt V a) = compAt θ τ (Formalism.L2.Theta.mt V a) * s →
        sᵀ * (compAt θ τ (Formalism.L2.Theta.mt V a⁻¹))ᵀ = (compAt θ τ (Formalism.L2.Theta.mt V a⁻¹))ᵀ * sᵀ := by
      intro V τ s a ha
      let u : GL (Fin V.rank) ℂ := Formalism.UG.bc ((θ τ).comp (infPart D)) (matHom V a)
      have hc : Commute s (u : Matrix (Fin V.rank) (Fin V.rank) ℂ) := ha
      have hc' : s * ((u⁻¹ : GL (Fin V.rank) ℂ) : Matrix (Fin V.rank) (Fin V.rank) ℂ) = _ := hc.units_inv_right
      rw [← Matrix.transpose_mul, ← Matrix.transpose_mul]
      exact congrArg Matrix.transpose hc'.symm
    have := h.vac (fun τ => (sS τ)ᵀ) (fun τ => (sT τ)ᵀ) (fun τ => cartan_tr (gS τ) (hsS τ))
      (fun τ => cartan_tr (gT τ) (hsT τ)) _ (dualG_mem_GinfC S ΛS hS hk) _ (dualG_mem_GinfC T ΛT hT hg)
      (fun τ => comm (dualSp S ΛS hS) τ (sS τ) k (ck τ)) (fun τ => comm (dualSp T ΛT hT) τ (sT τ) g (cg τ))
      _ (theta_trF ψ S T ΛS ΛT hS hT hf) (fun τ z => by
        have h1 := congrArg trF (hv τ zᵀ)
        have h2 : (cplxO (sS τ)ᵀ (sT τ)ᵀ z)ᵀ = cplxO (sT τ) (sS τ) zᵀ := by
          rw [cplxO, cplxO, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.transpose_transpose, Matrix.mul_assoc]
        rw [annih, map_add, map_smul, map_zero] at h1
        rw [annih, dRho_tr ψ S T ΛS ΛT hS hT hθ, dRho_tr ψ S T ΛS ΛT hS hT hθ, h2]
        exact h1)
    rw [swapOm_apply, this, map_smul, trF_trF]
    congr 1
    exact Finset.prod_congr rfl fun τ _ => detPlus_tr (sT τ) _ (sS τ) _
end GlobalTheory.DualSwap
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RatAut
open GlobalTheory.WeilParts GlobalTheory.FinWeil GlobalTheory.FinWeilO GlobalTheory.FockCompare GlobalTheory.VacUnique GlobalTheory.SplitScalar
variable {D : D7}
section Operators
variable {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
  {χS χT : (AE D)ˣ →* Circle} {of oi : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
theorem IsScalar.mul (hψ : IsStdChar D ψ (-1)) (hi : IsInfWeil ψ θ S T oi)
    (hcomm : ∀ p q f, IsThetaFunO ψ S T f → of p (oi q f) = oi q (of p f)) {p q : GA D S × GA D T} {c c' : ℂ}
    (h : IsScalar ψ of oi p c) (h' : IsScalar ψ of oi q c') (h1 : q.1 ∈ GQ S) (h2 : q.2 ∈ GQ T) :
    IsScalar ψ of oi (p * q) (c * c') := fun f hf => by
  have t : IsThetaFunO ψ S T (subst q f) := (GlobalTheory.T.rational_substitution_theta_heisenberg_unitary D ψ hψ S T _ h1 _ h2 f hf).1
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hcomm q p _ (hi.pres _ _ hf), h' f hf, map_smul,
    map_smul, h _ t, smul_smul, mul_comm c', subst_mul]
end Operators
end GlobalTheory.RatAut
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RatAut
open GlobalTheory.WeilParts GlobalTheory.FinWeil GlobalTheory.FinWeilO GlobalTheory.FockCompare GlobalTheory.VacUnique GlobalTheory.SplitScalar
variable {D : D7}
section Operators
variable {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
  {χS χT : (AE D)ˣ →* Circle} {of oi : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
theorem exists_isScalar (hψ : IsStdChar D ψ (-1)) (hf : IsFinWeil ψ S T ΛS ΛT χS χT of) (hi : IsInfWeil ψ θ S T oi)
    {p : GA D S × GA D T} (h1 : p.1 ∈ GQ S) (h2 : p.2 ∈ GQ T) : ∃ c : ℂ, ‖c‖ = 1 ∧ IsScalar ψ of oi p c := by
  have R := GlobalTheory.T.rational_substitution_theta_heisenberg_unitary D ψ hψ S T _ (inv_mem h1) _ (inv_mem h2)
  have R' := GlobalTheory.T.rational_substitution_theta_heisenberg_unitary D ψ hψ S T _ h1 _ h2
  obtain ⟨a, k, a1, a2, k1, k2, e1, e2⟩ := exists_parts p
  have hoi : ∀ f, IsThetaFunO ψ S T f → oi p f = oi a f := fun f h => by
    rw [e1, map_mul, Module.End.mul_apply, hi.triv k.1 k1 k.2 k2 f h]
  have hof : ∀ f, IsThetaFunO ψ S T f → of p f = of k f := fun f h => by
    rw [e2, map_mul, Module.End.mul_apply, hf.triv a.1 a1 a.2 a2 f h]
  have hth : ∀ u f, IsThetaFunO ψ S T f → IsThetaFunO ψ S T (heisO ψ S T u f) :=
    fun u f h => by
      have e : u = realIdem D • u + (1 - realIdem D) • u := by rw [← add_smul, add_sub_cancel, one_smul]
      rw [e, heisO_add_of_orth ψ S T (symplO_real_fin S T (real_smul_real u) (fin_smul_fin u))]
      exact GlobalTheory.WeilVacMove.isTheta_heisO_real hψ (real_smul_real u)
        (GlobalTheory.FinTranslate.isTheta_heisO_fin hψ.1 (fin_smul_fin u) h)
  obtain ⟨c, hc, h⟩ := GlobalTheory.T.schurLemma_thetaFunctions_orientedPair D ψ hψ S T (of p * oi p * subst p⁻¹)
    (fun f h => hf.pres _ _ (hi.pres _ _ (R f h).1))
    (fun w f h => by
      have t1 : IsThetaFunO ψ S T (subst p⁻¹ f) := (R f h).1
      have t2 : subst p⁻¹ (heisO ψ S T w f) = heisO ψ S T (actO S T p.1⁻¹ p.2⁻¹ w) (subst p⁻¹ f) := (R f h).2.1 w
      simp only [Module.End.mul_apply]
      rw [t2, hoi _ (hth _ _ t1), hi.Heisenberg₂ a.1 a1 a.2 a2 _ _ t1, hof _ (hth _ _ (hi.pres _ _ t1)),
        hf.Heisenberg₂ k.1 k1 k.2 k2 _ _ (hi.pres _ _ t1), ← act_mul, ← act_mul, ← hof _ (hi.pres _ _ t1), ← hoi _ t1,
        show k.1 * a.1 = p.1 from congrArg Prod.fst e2.symm, show k.2 * a.2 = p.2 from congrArg Prod.snd e2.symm,
        mul_inv_cancel, mul_inv_cancel, act_one])
    (fun μ 𝓕 hμ h𝓕 f h => by
      have t1 : IsThetaFunO ψ S T (subst p⁻¹ f) := (R f h).1
      simp only [Module.End.mul_apply]
      rw [hf.unit μ 𝓕 hμ h𝓕 _ _ (hi.pres _ _ t1), hi.unit μ 𝓕 hμ h𝓕 _ _ t1]
      exact (R f h).2.2 μ 𝓕 hμ h𝓕)
  refine ⟨c, hc, fun f hf' => ?_⟩
  have := h (subst p f) (R' f hf').1
  simp only [Module.End.mul_apply] at this
  rwa [← subst_mul, inv_mul_cancel, subst_one] at this
end Operators
end GlobalTheory.RatAut
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RatAut
open GlobalTheory.WeilParts GlobalTheory.FinWeil GlobalTheory.FinWeilO GlobalTheory.FockCompare GlobalTheory.VacUnique GlobalTheory.SplitScalar
variable {D : D7}
end GlobalTheory.RatAut
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RatAut
open GlobalTheory.WeilParts GlobalTheory.FinWeil GlobalTheory.FinWeilO GlobalTheory.FockCompare GlobalTheory.VacUnique GlobalTheory.SplitScalar
variable {D : D7}
section Finite
variable {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
theorem finite_data (hψ : IsStdChar D ψ (-1)) (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT) {lam : ℕ →* ℂ}
    (hlam : GoodNorm (sgO D) lam) {w : 𝓞 D.host.E} (hw : w + sgO D w = 1) {g : GA D S} {h : GA D T} {a b}
    (ha : IsRat S g a) (hb : IsRat T h⁻¹ b) (hΔ : (b ⊗ₖ aᵀ).det ≠ 0) (hd : (b ⊗ₖ aᵀ - 1).det ≠ 0) :
    Function.Bijective (fun x : Matrix (Fin T.rank) (Fin S.rank) D.host.E => b * x * a - x) ∧
    ∃ (n : ℕ) (t : Fin n → Matrix (Fin T.rank) (Fin S.rank) D.host.E) (c N M : ℕ), n ≠ 0 ∧ c ≠ 0 ∧ N ≠ 0 ∧
      (∀ k, b * t k * a - t k ∈ latQ S T ΛS ΛT) ∧
      (∀ y, b * y * a - y ∈ latQ S T ΛS ΛT → ∃! k, y - t k ∈ latQ S T ΛS ΛT) ∧
      ∑ k, gamQ ψ S T (sgO D w • (b * t k * a - t k)) (t k) = lam n ∧ lam n ^ 2 = n ∧
      ((c * n : ℕ) : ℚ) = |Algebra.norm ℚ ((N : D.host.E) ^ M * (b ⊗ₖ aᵀ - 1).det)| ∧
      ((c * idx (latF S T ΛS ΛT) ((latF S T ΛS ΛT).map (rhoF S T (g, h))) : ℕ) : ℚ) =
        |Algebra.norm ℚ ((N : D.host.E) ^ M * (b ⊗ₖ aᵀ).det)| := by
  obtain ⟨sd, fg, full, hidx⟩ := GlobalTheory.T.rational_lattice_selfDual_fg_full_index D ψ hψ S T ΛS ΛT hS hT
  rw [hidx g h a b ha hb]
  rw [← det_sandw] at hΔ ⊢
  rw [← det_sandw_sub_one] at hd ⊢
  have hbij : Function.Bijective ⇑(sandw b a - 1) :=
    (Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 hd.isUnit)
  refine ⟨hbij, ?_⟩
  set A := (latQ S T ΛS ΛT).toAddSubgroup with hA
  obtain ⟨N, hN, hNA⟩ : ∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ A, N • sandw b a x ∈ A := by
    obtain ⟨s, hs⟩ := fg
    choose k hk hk' using full
    refine ⟨∏ y ∈ s, k (sandw b a y), Finset.prod_ne_zero_iff.2 fun y _ => (hk _).ne', fun x hx => ?_⟩
    rw [← hs] at hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun y => k (sandw b a y)) hx
      rw [hm, mul_comm, mul_smul]
      exact nsmul_mem (hk' _) m
    | zero => rw [map_zero, smul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add, smul_add]; exact add_mem hx hy
    | neg x _ hx => rw [map_neg, smul_neg]; exact neg_mem hx
  have i1 := GlobalTheory.T.relIndex_map_nsmul_comap_eq_abs_norm_pow_mul_det _ _ A fg full (sandw b a - 1) N hN hd fun x hx => by
    rw [LinearMap.sub_apply, smul_sub]
    exact sub_mem (hNA x hx) (nsmul_mem hx N)
  have i2 := GlobalTheory.T.relIndex_map_nsmul_comap_eq_abs_norm_pow_mul_det _ _ A fg full (sandw b a) N hN hΔ hNA
  set B₁ := A.comap (sandw b a - 1).toAddMonoidHom with hB₁
  set B₂ := A.comap (sandw b a).toAddMonoidHom with hB₂
  set NA := A.map (N • AddMonoidHom.id _) with hNA'
  have e12 : A ⊓ B₁ = A ⊓ B₂ := by
    ext x
    refine and_congr_right fun hx => ?_
    show sandw b a x - x ∈ A ↔ sandw b a x ∈ A
    exact ⟨fun h => by simpa using add_mem h hx, fun h => sub_mem h hx⟩
  have hle : NA ≤ A ⊓ B₂ := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨nsmul_mem hx N, ?_⟩
    show sandw b a (N • x) ∈ A
    rw [map_nsmul]
    exact hNA x hx
  have m1 := AddSubgroup.relIndex_mul_relIndex NA (A ⊓ B₁) B₁ (e12 ▸ hle) inf_le_right
  have m2 := AddSubgroup.relIndex_mul_relIndex NA (A ⊓ B₂) B₂ hle inf_le_right
  rw [AddSubgroup.inf_relIndex_right] at m1 m2
  rw [e12] at m1
  have h0 : NA.relIndex (A ⊓ B₂) * A.relIndex B₁ ≠ 0 := by
    rw [m1, ← Nat.cast_ne_zero (R := ℚ), i1, abs_ne_zero, Algebra.norm_ne_zero_iff]
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hN)) hd
  obtain ⟨t, t1, t2⟩ := exists_transversal A B₁ (right_ne_zero_of_mul h0)
  obtain ⟨g1, g2⟩ := gauss_isometry (isHeis_gamQ hψ.1 S T hw) hlam sd ((sandw b a).restrictScalars (𝓞 D.host.E))
    (fun x y => by
      show ψ (symplO S T (finRat S T (b * x * a)) (finRat S T (b * y * a))) = _
      rw [finRat_sandw ha hb, finRat_sandw ha hb, GlobalTheory.T.symplecticForm_unitaryPairAction]
      rfl) hbij.2 _ t t1 t2
  exact ⟨_, t, _, N, _, right_ne_zero_of_mul h0, left_ne_zero_of_mul h0, hN, t1, t2, g1, g2, m1 ▸ i1, m2 ▸ i2⟩
end Finite
end GlobalTheory.RatAut
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RatAut
open GlobalTheory.WeilParts GlobalTheory.FinWeil GlobalTheory.FinWeilO GlobalTheory.FockCompare GlobalTheory.VacUnique GlobalTheory.SplitScalar
variable {D : D7}
section Main
open GlobalTheory.SplitDetChar
variable {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
  {η : (AE D)ˣ →* Circle} {of oi : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
  {sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ} {sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ}
set_option maxHeartbeats 1000000
theorem scalar_const (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT)
    (hη : IsEtaTilde D η) (hf : IsFinWeil ψ S T ΛS ΛT (η ^ S.rank) (η ^ T.rank) of) (hi : IsInfWeil ψ θ S T oi)
    (cS : ∀ τ, IsCartanInv (gramAt D S τ) (sS τ)) (cT : ∀ τ, IsCartanInv (gramAt D T τ) (sT τ)) :
    ∃ e s : ℂ, s ≠ 0 ∧ ∀ g h a b, IsRat S g a → IsRat T h⁻¹ b →
      (∀ τ, sS τ * a.map (tauE D τ) = a.map (tauE D τ) * sS τ) → (∀ τ, sT τ * b.map (tauE D τ) = b.map (tauE D τ) * sT τ) →
      (b ⊗ₖ aᵀ - 1).det ≠ 0 → ∀ c : ℂ, c ≠ 0 → IsScalar ψ of oi (g, h) c → ∃ r : ℝ, 0 < r ∧ c * e = r * s := by
  obtain ⟨lam, hlam, hsq⟩ := exists_goodNorm D
  obtain ⟨w, Om, hO⟩ := exists_isLatRep hψ hS hT hlam
  obtain ⟨ε, hε⟩ := exists_isHalfIdem D
  obtain ⟨κ, κ', k1, k2, k3⟩ := exists_phi hη.2.2.1 hε
  obtain ⟨e, he⟩ := GlobalTheory.T.integral_gaussian_real_isometry_no_fixed D S T sS sT cS cT
  refine ⟨e, η (κ ((-1) ^ Fintype.card (Fin T.rank × Fin S.rank))), Circle.coe_ne_zero _,
    fun g h a b ha hb sa sb hd c hc H => ?_⟩
  obtain ⟨d1, d2⟩ := det_unitary_sub_one (P := T.gram ⊗ₖ S.gram⁻¹ᵀ) (by
    rw [Matrix.det_kronecker, Matrix.det_transpose]
    exact mul_ne_zero (pow_ne_zero _ (GlobalTheory.LatVac.gram_det_isUnit T).ne_zero)
      (pow_ne_zero _ (Matrix.isUnit_nonsing_inv_det _ (GlobalTheory.LatVac.gram_det_isUnit S)).ne_zero))
    (kronecker_unitary (GlobalTheory.LatVac.gram_det_isUnit S) ha.unitary hb.unitary)
  have hΔ := left_ne_zero_of_mul_eq_one d1
  obtain ⟨hbij, n, t, c₀, N, M, hn, hc₀, hN, t1, t2, g1, g2, i1, i2⟩ := finite_data hψ hS hT hlam hO.hw ha hb hΔ hd
  have hk : ∀ τ, b.map (tauE D τ) ⊗ₖ (a.map (tauE D τ))ᵀ = (tauE D τ).mapMatrix (b ⊗ₖ aᵀ) := fun τ => by
    ext i j
    exact ((tauE D τ).map_mul _ _).symm
  have hk1 : ∀ τ, (b.map (tauE D τ) ⊗ₖ (a.map (tauE D τ))ᵀ).det = tauE D τ (b ⊗ₖ aᵀ).det := fun τ => by
    rw [hk, RingHom.map_det]
  have hk2 : ∀ τ, (b.map (tauE D τ) ⊗ₖ (a.map (tauE D τ))ᵀ - 1).det = tauE D τ (b ⊗ₖ aᵀ - 1).det := fun τ => by
    rw [hk, RingHom.map_det, map_sub, map_one]
  have hb' : ∀ τ, b.map (tauE D τ) * compAt θ τ (Formalism.L2.Theta.mt T h) = 1 := fun τ => by
    rw [← hb.compAt hθ, ← compAt_mul, inv_mul_cancel, compAt_fin θ τ (one_mem _)]
  obtain ⟨hI, r₂, p₂, h2⟩ := he (fun τ => a.map (tauE D τ)) (fun τ => compAt θ τ (Formalism.L2.Theta.mt S g⁻¹))
    (fun τ => b.map (tauE D τ)) (fun τ => compAt θ τ (Formalism.L2.Theta.mt T h)) fun τ =>
    ⟨by rw [← ha.compAt hθ, ← compAt_mul, mul_inv_cancel, compAt_fin θ τ (one_mem _)], hb' τ,
      map_tau_unitary ha.unitary τ, map_tau_unitary hb.unitary τ, sa τ, sb τ,
      by rw [hk2]; exact (map_ne_zero _).2 hd⟩
  simp only [hk1, hk2, Finset.prod_mul_distrib] at h2
  have hv := oi_vac hi cS cT g h (fun τ => by rw [ha.compAt hθ]; exact sa τ) fun τ => by
    have e1 := mul_eq_one_comm.1 (hb' τ)
    calc _ = compAt θ τ (Formalism.L2.Theta.mt T h) * (b.map (tauE D τ) * sT τ) * compAt θ τ (Formalism.L2.Theta.mt T h) := by
          rw [← Matrix.mul_assoc, e1, Matrix.one_mul]
      _ = _ := by rw [← sb, Matrix.mul_assoc, Matrix.mul_assoc, hb', Matrix.mul_one]
  set δ := ∏ τ, detPlus (sS τ) (sT τ) (compAt θ τ (Formalism.L2.Theta.mt S g⁻¹)) (compAt θ τ (Formalism.L2.Theta.mt T h)) with hδ
  have hδ0 : δ ≠ 0 := fun h0 => by
    obtain ⟨f, f0, hf⟩ := GlobalTheory.VacuumO.exists_ne_zero ψ θ hψ hθ S T sS sT cS cT ΛS ΛT hS hT
    have h1 := hf 1
    simp only [one_mul] at h1
    have h3 := hv f h1.1 h1.2.2
    rw [h0, zero_smul] at h3
    apply f0
    have h4 : oi ((g, h)⁻¹ * (g, h)) f = 0 := by rw [map_mul, Module.End.mul_apply, h3, map_zero]
    rwa [inv_mul_cancel, map_one] at h4
  have da : a.det ≠ 0 := left_ne_zero_of_mul_eq_one
    (det_unitary_sub_one (GlobalTheory.LatVac.gram_det_isUnit S).ne_zero ha.unitary).1
  have db : b.det ≠ 0 := left_ne_zero_of_mul_eq_one
    (det_unitary_sub_one (GlobalTheory.LatVac.gram_det_isUnit T).ne_zero hb.unitary).1
  have hof := GlobalTheory.T.finiteWeilRep_eq_latticeIntertwiner_mul_character D ψ hψ S T ΛS ΛT hS hT _ _ _ _ (hecke_pow hη _).1 (hecke_pow hη _).1 (hecke_pow hη _).2
    (hecke_pow hη _).2 of hf lam hlam hsq w Om hO ε hε g h (κ (Units.mk0 _ da)) (κ (Units.mk0 _ db)⁻¹)
    (by rw [k1, show Formalism.L2.Theta.mt S g = _ from ha, Units.val_mk0, RingHom.map_det]; rfl)
    (by
      have e1 := congrArg Matrix.det (mt_mul_inv T h)
      rw [Matrix.det_mul, Matrix.det_one, show Formalism.L2.Theta.mt T h⁻¹ = _ from hb, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at e1
      rw [k1, Units.val_inv_eq_inv_val, Units.val_mk0]
      congr 2
      rw [← one_mul (incA D _), ← e1, mul_assoc, ← RingHom.map_mul, mul_inv_cancel₀ db, RingHom.map_one, mul_one])
  set z := ((η ^ T.rank) (κ (Units.mk0 _ da)))⁻¹ * (η ^ S.rank) (κ (Units.mk0 _ db)⁻¹) with hz
  obtain ⟨r₁, p₁, h1⟩ := GlobalTheory.T.rationalIsometry_vacuumScalar_gaussSum_integral D ψ hψ θ hθ S T sS sT cS cT ΛS ΛT hS hT w hO.hw g h a b ha hb hbij hI
    (c⁻¹ * δ * z * (lam (idx (latF S T ΛS ΛT) ((latF S T ΛS ΛT).map (rhoF S T (g, h)))))⁻¹)
    (fun f f1 f2 x => by
      have e1 := congrFun (H f f.2) x
      rw [hv f f.2 f2, map_smul, hof, hO.vac _ f f1, normOp, Submodule.coe_smul] at e1
      simp only [Pi.smul_apply, smul_eq_mul, subst_apply] at e1
      rw [← one_mul (f.1 _), ← inv_mul_cancel₀ hc, mul_assoc, ← e1]
      ring) n t t1 t2
  rw [g1] at h1
  have hN' : (N : D.host.E) ^ M ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hN)
  obtain ⟨r₃, p₃, h3⟩ := GlobalTheory.T.etaTildeHeckeChar_split_mul_sign_of_norm_formula D η hη lam hlam hsq ε hε _ _ (mul_ne_zero hN' hd) i1
    (κ' (Units.mk0 _ hN' * Units.mk0 _ hd)) (k2 _)
  obtain ⟨r₄, p₄, h4⟩ := GlobalTheory.T.etaTildeHeckeChar_split_mul_sign_of_norm_formula D η hη lam hlam hsq ε hε _ _ (mul_ne_zero hN' hΔ) i2
    (κ' (Units.mk0 _ hN' * Units.mk0 _ hΔ)) (k2 _)
  simp only [map_mul (tauE D _), map_mul lam, Finset.prod_mul_distrib] at h3 h4
  refine final_algebra p₁ p₂ p₃ p₄ hn hc hδ0 (Circle.coe_ne_zero z) h1 h2 h3 h4 g2 ?_
  rw [← Circle.coe_mul, ← Circle.coe_mul]
  congr 1
  have u0 : Units.mk0 _ hΔ = Units.mk0 _ db ^ S.rank * Units.mk0 _ da ^ T.rank := Units.ext (by
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_mk0, Units.val_mk0,
      Matrix.det_kronecker, Matrix.det_transpose, Fintype.card_fin, Fintype.card_fin])
  have u1 : Units.mk0 _ hΔ * star (Units.mk0 _ hΔ) = 1 := Units.ext d1
  have u2 : Units.mk0 _ hΔ * star (Units.mk0 _ hd) = (-1) ^ Fintype.card (Fin T.rank × Fin S.rank) * Units.mk0 _ hd :=
    Units.ext (by simpa using d2)
  have v0 : z * η (κ (Units.mk0 _ hΔ)) = 1 := by
    rw [hz, u0]
    simp only [MonoidHom.pow_apply, map_mul, map_pow, map_inv]
    group
  exact phase_identity (η.comp κ) (η.comp κ') star k3 v0 u1 u2
end Main
end GlobalTheory.RatAut
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RatAut
open GlobalTheory.WeilParts GlobalTheory.FinWeil GlobalTheory.FinWeilO GlobalTheory.FockCompare GlobalTheory.VacUnique GlobalTheory.SplitScalar
variable {D : D7}
section Final
variable {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
  {η : (AE D)ˣ →* Circle} {of oi : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
  {sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ} {sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ}
set_option maxHeartbeats 1000000
theorem isScalar_one_of_comm (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT)
    (hη : IsEtaTilde D η) (hf : IsFinWeil ψ S T ΛS ΛT (η ^ S.rank) (η ^ T.rank) of) (hi : IsInfWeil ψ θ S T oi)
    (cS : ∀ τ, IsCartanInv (gramAt D S τ) (sS τ)) (cT : ∀ τ, IsCartanInv (gramAt D T τ) (sT τ))
    {g : GA D S} {h : GA D T} {a b} (ha : IsRat S g a) (hb : IsRat T h⁻¹ b)
    (sa : ∀ τ, sS τ * a.map (tauE D τ) = a.map (tauE D τ) * sS τ)
    (sb : ∀ τ, sT τ * b.map (tauE D τ) = b.map (tauE D τ) * sT τ) : IsScalar ψ of oi (g, h) 1 := by
  obtain ⟨e, s, hs, H⟩ := scalar_const hψ hθ hS hT hη hf hi cS cT
  obtain ⟨t, ht, ht'⟩ := (infinite_norm_one D).exists_notMem_finite
    ((finite_det_smul_sub_one (b ⊗ₖ aᵀ)).union (finite_det_smul_sub_one
      ((1 : Matrix (Fin T.rank) (Fin T.rank) D.host.E) ⊗ₖ (1 : Matrix (Fin S.rank) (Fin S.rank) D.host.E)ᵀ)))
  rw [Set.mem_union, not_or] at ht'
  obtain ⟨k, hk, rk⟩ := exists_of_unitary T (a := t • 1) (by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, show t * star t = 1 from ht, one_smul])
  have hsm : ∀ (m : Matrix (Fin T.rank) (Fin T.rank) D.host.E) τ,
      (t • m).map (tauE D τ) = tauE D τ t • m.map (tauE D τ) := fun m τ => by
    ext i j
    exact (tauE D τ).map_mul _ _
  have hone : ∀ (n : ℕ) τ, (1 : Matrix (Fin n) (Fin n) D.host.E).map (tauE D τ) = 1 := fun n τ =>
    Matrix.map_one _ (tauE D τ).map_zero (tauE D τ).map_one
  have hh : h ∈ GQ T := (inv_mem_iff).1 hb.mem
  obtain ⟨c, hc, sc⟩ := exists_isScalar (p := (g, h)) hψ hf hi ha.mem hh
  obtain ⟨c', hc', sc'⟩ := exists_isScalar (p := (1, k⁻¹)) hψ hf hi (one_mem _) (inv_mem hk)
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (hc ▸ one_ne_zero)
  have hc0' : c' ≠ 0 := norm_ne_zero_iff.1 (hc' ▸ one_ne_zero)
  obtain ⟨r', p', e'⟩ := H 1 k⁻¹ 1 (t • 1) (isRat_one S) (by rwa [inv_inv])
    (fun τ => by rw [hone, Matrix.mul_one, Matrix.one_mul])
    (fun τ => by rw [hsm, hone, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul])
    (by rw [Matrix.smul_kronecker]; exact ht'.2) c' hc0' sc'
  obtain ⟨r, p, e''⟩ := H (g * 1) (h * k⁻¹) a (t • b) (by rwa [mul_one])
    (by
      have := rk.mul hb
      rwa [Matrix.smul_mul, Matrix.one_mul, ← inv_inv k, ← _root_.mul_inv_rev] at this)
    sa (fun τ => by rw [hsm, Matrix.mul_smul, Matrix.smul_mul, sb])
    (by rw [Matrix.smul_kronecker]; exact ht'.1) (c * c') (mul_ne_zero hc0 hc0')
    (sc.mul hψ hi (of_oi_comm hψ hS hT hη hf hi) sc' (one_mem _) (inv_mem hk))
  have q' : (r' : ℂ) ≠ 0 := by exact_mod_cast p'.ne'
  have e1 : c = ((r / r' : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, eq_div_iff q']
    refine mul_right_cancel₀ hs ?_
    rw [← e'', mul_assoc, ← e', mul_assoc]
  have e2 : r / r' = 1 := by
    rw [e1, Complex.norm_real, Real.norm_of_nonneg (div_pos p p').le] at hc
    exact hc
  rwa [e1, e2, Complex.ofReal_one] at sc
end Final
end GlobalTheory.RatAut
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
namespace GlobalTheory.ChiGrid
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
end GlobalTheory.ChiGrid
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RatAut
open GlobalTheory.WeilParts GlobalTheory.FinWeil GlobalTheory.FinWeilO GlobalTheory.FockCompare GlobalTheory.VacUnique GlobalTheory.SplitScalar
variable {D : D7}
end GlobalTheory.RatAut
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RatAut
open GlobalTheory.WeilParts GlobalTheory.FinWeil GlobalTheory.FinWeilO GlobalTheory.FockCompare GlobalTheory.VacUnique GlobalTheory.SplitScalar
variable {D : D7}
theorem rat_induction (V : HSp D) (P : GA D V → Prop) (h1 : P 1) (hm : ∀ g ∈ GQ V, ∀ g' ∈ GQ V, P g → P g' → P (g * g'))
    (hr : ∀ g (x : Fin V.rank → D.host.E) (c : D.host.E), star x ⬝ᵥ V.gram *ᵥ x ≠ 0 →
      IsRat V g (1 + c • Matrix.vecMulVec x (star x ᵥ* V.gram)) → P g) : ∀ g ∈ GQ V, P g := by
  intro g hg
  obtain ⟨a, ha⟩ := exists_isRat hg
  have hc : ∀ x : D.host.E, D.host.conj x = star x := fun x => (GlobalTheory.SplitIdem.star_eq_conj D x).symm
  have hh : ∀ x y, GlobalTheory.UnRep.hermE D.host.conj V.gramᵀ x y = star y ⬝ᵥ V.gram *ᵥ x := fun x y => by
    simp only [GlobalTheory.UnRep.hermE, hc, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Pi.star_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hun : ∀ m, GlobalTheory.UnRep.IsUnE D.host.conj V.gramᵀ m ↔ mᴴ * V.gram * m = V.gram := fun m => by
    have e : ∀ x y, star (m *ᵥ y) ⬝ᵥ V.gram *ᵥ m *ᵥ x = star y ⬝ᵥ (mᴴ * V.gram * m) *ᵥ x := fun x y => by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    simp only [GlobalTheory.UnRep.IsUnE, hh, e]
    refine ⟨fun h => ?_, fun h x y => by rw [h]⟩
    ext i j
    simpa using h (Pi.single j 1) (Pi.single i 1)
  have hG : GlobalTheory.UnRep.IsHermForm D.host.conj V.gramᵀ := by
    refine ⟨fun x => by rw [hc, hc, star_star], fun h => ?_, fun i j => by rw [hc]; exact GlobalTheory.LatVac.gram_star V _ _,
      by rw [Matrix.det_transpose]; exact (GlobalTheory.LatVac.gram_det_isUnit V).ne_zero⟩
    have e := GlobalTheory.DualPairCheck.star_purely_imaginary_eq_neg D
    rw [← hc, h, AlgEquiv.one_apply] at e
    exact GlobalTheory.ChiGrid.cmHost_imaginaryGenerator_ne_zero (D := D) (by linear_combination e / 2)
  obtain ⟨l, hl, rfl⟩ := GlobalTheory.UnRep.isUnE_eq_prod_refl ℚ _ D.host.conj _ _ hG a ((hun a).2 ha.unitary)
  clear hg
  induction l generalizing g with
  | nil => exact ha.ext (isRat_one V) ▸ h1
  | cons p l ih =>
    obtain ⟨p1, p2⟩ := hl p List.mem_cons_self
    obtain ⟨g₁, m1, r1⟩ := exists_of_unitary V
      ((hun _).1 ((GlobalTheory.UnRep.ReflLaws.refl_laws ℚ _ D.host.conj _ _ hG p.1 p1).2.2.2 p.2 p2))
    obtain ⟨g₂, m2, r2⟩ := exists_of_unitary V
      ((hun _).1 (GlobalTheory.UnRep.ReflGen.isUnE_prod hG l fun q hq => hl q (List.mem_cons_of_mem _ hq)))
    rw [List.map_cons, List.prod_cons] at ha
    rw [ha.ext (r1.mul r2)]
    refine hm _ m1 _ m2 (hr g₁ p.1 ((p.2 - 1) / GlobalTheory.UnRep.hermE D.host.conj V.gramᵀ p.1 p.1) (hh _ _ ▸ p1) ?_)
      (ih g₂ (fun q hq => hl q (List.mem_cons_of_mem _ hq)) r2)
    rw [← Matrix.mulVec_transpose]
    have e : (fun b => D.host.conj (p.1 b)) = star p.1 := funext fun b => hc _
    rw [← e]
    exact r1
end GlobalTheory.RatAut
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RatAut
open GlobalTheory.WeilParts GlobalTheory.FinWeil GlobalTheory.FinWeilO GlobalTheory.FockCompare GlobalTheory.VacUnique GlobalTheory.SplitScalar
variable {D : D7}
section Final
variable {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
  {η : (AE D)ˣ →* Circle} {of oi : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
  {sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ} {sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ}
theorem of_oi_eq_subst (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT)
    (hη : IsEtaTilde D η) (hf : IsFinWeil ψ S T ΛS ΛT (η ^ S.rank) (η ^ T.rank) of) (hi : IsInfWeil ψ θ S T oi)
    {γ : GA D S} (hγ : γ ∈ GQ S) {γ' : GA D T} (hγ' : γ' ∈ GQ T) (f : WO S T → ℂ) (h : IsThetaFunO ψ S T f) :
    of (γ, γ') (oi (γ, γ') f) = fun w => f (actO S T γ⁻¹ γ'⁻¹ w) := by
  have hc : ∀ (V : HSp D) τ, ∃ s, IsCartanInv (gramAt D V τ) s := fun V τ =>
    GlobalTheory.Mem.ThetaNonzero.exists_isCartanInv (GlobalTheory.SmoothForms.RealPts.gramAt_herm V τ)
      (GlobalTheory.SmoothForms.RealPts.gramAt_unit V τ)
  choose s hs using hc
  have hone : ∀ (V : HSp D) τ, s V τ * (1 : Matrix (Fin V.rank) (Fin V.rank) D.host.E).map (tauE D τ) =
      (1 : Matrix (Fin V.rank) (Fin V.rank) D.host.E).map (tauE D τ) * s V τ := fun V τ => by
    rw [Matrix.map_one _ (tauE D τ).map_zero (tauE D τ).map_one, Matrix.mul_one, Matrix.one_mul]
  have hm := fun {p q : GA D S × GA D T} (h1 : IsScalar ψ of oi p 1) (h2 : IsScalar ψ of oi q 1) a b =>
    mul_one (1 : ℂ) ▸ h1.mul hψ hi (of_oi_comm hψ hS hT hη hf hi) h2 a b
  have r1 : IsRat T (1 : GA D T)⁻¹ 1 := by rw [inv_one]; exact isRat_one T
  have h1 : IsScalar ψ of oi (1, 1) 1 :=
    isScalar_one_of_comm hψ hθ hS hT hη hf hi (hs S) (hs T) (isRat_one S) r1 (hone S) (hone T)
  have hA : IsScalar ψ of oi (γ, 1) 1 := by
    refine rat_induction S (fun g => IsScalar ψ of oi (g, 1) 1) h1 (fun g _ g' hg' a b => ?_) (fun g x c hx hg => ?_) γ hγ
    · have := hm a b hg' (one_mem _)
      rwa [Prod.mk_mul_mk, mul_one] at this
    · choose s' a b using exists_cartan_refl S x c hx
      exact isScalar_one_of_comm hψ hθ hS hT hη hf hi a (hs T) hg r1 b (hone T)
  have hB : IsScalar ψ of oi (1, γ'⁻¹⁻¹) 1 := by
    refine rat_induction T (fun g => IsScalar ψ of oi (1, g⁻¹) 1) (by rw [inv_one]; exact h1)
      (fun g hg g' _ a b => ?_) (fun g x c hx hg => ?_) _ (inv_mem hγ')
    · have := hm b a (one_mem _) (inv_mem hg)
      rwa [Prod.mk_mul_mk, mul_one, ← _root_.mul_inv_rev] at this
    · choose s' a b using exists_cartan_refl T x c hx
      exact isScalar_one_of_comm hψ hθ hS hT hη hf hi (hs S) a (isRat_one S) (by rwa [inv_inv]) (hone S) b
  rw [inv_inv] at hB
  have := hm hA hB (one_mem _) hγ' f h
  rwa [Prod.mk_mul_mk, mul_one, one_mul, one_smul] at this
end Final
end GlobalTheory.RatAut
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RatAut
open GlobalTheory.WeilParts GlobalTheory.FinWeil GlobalTheory.FinWeilO GlobalTheory.FockCompare GlobalTheory.VacUnique GlobalTheory.SplitScalar
variable {D : D7}
section Final
variable {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
  {η : (AE D)ˣ →* Circle} {of oi : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
  {sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ} {sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ}
theorem of_oi_apply_zero (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT)
    (hη : IsEtaTilde D η) (hf : IsFinWeil ψ S T ΛS ΛT (η ^ S.rank) (η ^ T.rank) of) (hi : IsInfWeil ψ θ S T oi)
    {γ : GA D S} (hγ : γ ∈ GQ S) {γ' : GA D T} (hγ' : γ' ∈ GQ T) (f : WO S T → ℂ) (h : IsThetaFunO ψ S T f) :
    of (γ, γ') (oi (γ, γ') f) 0 = f 0 := by
  rw [of_oi_eq_subst hψ hθ hS hT hη hf hi hγ hγ' f h]
  show f (actO S T γ⁻¹ γ'⁻¹ 0) = f 0
  rw [actO, Matrix.mul_zero, Matrix.zero_mul]
end Final
end GlobalTheory.RatAut
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RatAut
open GlobalTheory.WeilParts GlobalTheory.FinWeil GlobalTheory.FinWeilO GlobalTheory.FockCompare GlobalTheory.VacUnique GlobalTheory.SplitScalar
variable {D : D7}
theorem automorphy_target : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ (S T : HSp D) (θ : InfFam D), IsInfFam θ → ∀ (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)), IsSelfDualC S ΛS → IsSelfDualC T ΛT → ∀ η, IsEtaTilde D η → ∀ (of oi : (GA D S × GA D T →* Module.End ℂ (WO S T → ℂ))), IsFinWeil ψ S T ΛS ΛT (η ^ S.rank) (η ^ T.rank) of → IsInfWeil ψ θ S T oi → ∀ γ' ∈ GQ T, ∀ f, IsThetaFunO ψ S T f → of (1, γ') (oi (1, γ') f) 0 = f 0 :=
  fun _ _ hψ _ _ _ hθ _ _ hS hT _ hη _ _ hf hi _ hγ' f h =>
    of_oi_apply_zero hψ hθ hS hT hη hf hi (one_mem _) hγ' f h
end GlobalTheory.RatAut
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.thetaDistribution_invariant_rationalTarget : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ (S T : HSp D) (θ : InfFam D), IsInfFam θ → ∀ (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)), IsSelfDualC S ΛS → IsSelfDualC T ΛT → ∀ η, IsEtaTilde D η → ∀ (of oi : (GA D S × GA D T →* Module.End ℂ (WO S T → ℂ))), IsFinWeil ψ S T ΛS ΛT (η ^ S.rank) (η ^ T.rank) of → IsInfWeil ψ θ S T oi → ∀ γ' ∈ GQ T, ∀ f, IsThetaFunO ψ S T f → of (1, γ') (oi (1, γ') f) 0 = f 0 := by
  first | exact @GlobalTheory.RatAut.automorphy_target | exact GlobalTheory.RatAut.automorphy_target | (intros; apply GlobalTheory.RatAut.automorphy_target <;> assumption)
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.DualSwap
variable {D : D7}
variable (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
  (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT)
theorem automorphy_source : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ (S T : HSp D) (θ : InfFam D), IsInfFam θ → ∀ (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)), IsSelfDualC S ΛS → IsSelfDualC T ΛT → ∀ η, IsEtaTilde D η → ∀ (of oi : (GA D S × GA D T →* Module.End ℂ (WO S T → ℂ))), IsFinWeil ψ S T ΛS ΛT (η ^ S.rank) (η ^ T.rank) of → IsInfWeil ψ θ S T oi → ∀ γ ∈ GQ S, ∀ f, IsThetaFunO ψ S T f → of (γ, 1) (oi (γ, 1) f) 0 = f 0 := by
  intro D ψ hψ S T θ hθ ΛS ΛT hS hT η hη of oi hf hi γ hγ f hth
  obtain ⟨γ', hγ', rfl⟩ := exists_dualG_of_GQ S ΛS hS hγ
  have := GlobalTheory.T.thetaDistribution_invariant_rationalTarget D ψ hψ (dualSp T ΛT hT) (dualSp S ΛS hS) θ hθ _ _ (dualSp_selfDual T ΛT hT)
    (dualSp_selfDual S ΛS hS) η hη _ _ (swap_fin ψ S T ΛS ΛT hS hT hf) (swap_inf ψ S T ΛS ΛT hS hT hθ hi) γ' hγ' _
    (theta_trF' ψ S T ΛS ΛT hS hT hth)
  rw [swapOm_apply, swapOm_apply, map_one] at this
  exact this
end GlobalTheory.DualSwap
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.thetaDistribution_automorphy_source_group : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ (S T : HSp D) (θ : InfFam D), IsInfFam θ → ∀ (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)), IsSelfDualC S ΛS → IsSelfDualC T ΛT → ∀ η, IsEtaTilde D η → ∀ (of oi : (GA D S × GA D T →* Module.End ℂ (WO S T → ℂ))), IsFinWeil ψ S T ΛS ΛT (η ^ S.rank) (η ^ T.rank) of → IsInfWeil ψ θ S T oi → ∀ γ ∈ GQ S, ∀ f, IsThetaFunO ψ S T f → of (γ, 1) (oi (γ, 1) f) 0 = f 0 := by
  first | exact @GlobalTheory.DualSwap.automorphy_source | exact GlobalTheory.DualSwap.automorphy_source | (intros; apply GlobalTheory.DualSwap.automorphy_source <;> assumption)
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.WeilProduct
open GlobalTheory.FinWeilO GlobalTheory.FinWeil GlobalTheory.SplitScalar
variable {D : D7} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
  {χS χT : (AE D)ˣ →* Circle} {of oi : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
theorem continuous_product (hψ : IsStdChar D ψ (-1)) (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT)
    (hf : IsFinWeil ψ S T ΛS ΛT χS χT of) (hi : IsInfWeil ψ θ S T oi) {f : WO S T → ℂ}
    (h1 : IsThetaFunO ψ S T f) (u : WO S T) : Continuous fun p : GA D S × GA D T => of p (oi p f) u := by
  haveI : IsTopologicalGroup (GA D S) := inferInstanceAs (IsTopologicalGroup (HR (AF D.host.F) D.sp.cm.sig S.gram))
  haveI : IsTopologicalGroup (GA D T) := inferInstanceAs (IsTopologicalGroup (HR (AF D.host.F) D.sp.cm.sig T.gram))
  refine continuous_iff_continuousAt.2 fun q => ?_
  have h2 : Filter.Tendsto (fun p => p * q⁻¹) (𝓝 q) (𝓝 1) :=
    (continuous_id.mul continuous_const).tendsto' q 1 (mul_inv_cancel q)
  have h3 := hf.pres q f h1
  have h4 : ∀ᶠ p in 𝓝 q, ∃ c : ℂ, of p f = c • of q f := by
    filter_upwards [h2.eventually (eventually_smul hψ hS hT hf h3)] with p hp
    rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right] at hp
  by_cases h0 : of q f = 0
  · refine continuousAt_const.congr (f := fun _ => (0 : ℂ)) ?_
    filter_upwards [h4] with p hp
    obtain ⟨c, hc⟩ := hp
    rw [fin_inf_comm hψ hS hT hf hi p p h1, hc, h0, smul_zero, map_zero]
    rfl
  · obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
    have hx' : of q f x ≠ 0 := hx
    refine (((hf.cont f h1 x).div_const (of q f x)).mul (hi.cont _ h3 u)).continuousAt.congr ?_
    filter_upwards [h4] with p hp
    obtain ⟨c, hc⟩ := hp
    show of p f x / of q f x * oi p (of q f) u = _
    rw [fin_inf_comm hψ hS hT hf hi p p h1, hc, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_div_cancel_right₀ _ hx']
end GlobalTheory.WeilProduct
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.WeilProduct
open GlobalTheory.FinWeilO
variable {D : D7}
theorem exists_weilDatum_etaTilde : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ (S T : HSp D) (θ : InfFam D), IsInfFam θ → ∀ (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)), IsSelfDualC S ΛS → IsSelfDualC T ΛT → ∀ η, IsEtaTilde D η → ∃ om, IsWeilDatumO ψ S T (η ^ S.rank) (η ^ T.rank) om ∧ (∀ v ε, NonSplitAt D v ε → FixesVacAt ψ S T ΛS ΛT om v ε) ∧ VacCharPlus ψ θ S T om := by
  intro D ψ hψ S T θ hθ ΛS ΛT hS hT η hη
  obtain ⟨of, hf⟩ := exists_isFinWeil D ψ hψ S T ΛS ΛT hS hT _ _ (isHeckeChar_pow hη.1 S.rank)
    (isHeckeChar_pow hη.1 T.rank) (resEta_pow hη.2.2.1 _) (resEta_pow hη.2.2.1 _)
  obtain ⟨oi, hi⟩ := GlobalTheory.RealWeil.exists_isInfWeil D ψ hψ θ hθ S T
  have hcomm := fun p q f h1 => fin_inf_comm hψ hS hT hf hi p q (f := f) h1
  obtain ⟨om, hom⟩ := exists_extend (thetaSub ψ S T)
    ({ toFun := fun p => (of p * oi p).restrict fun f h1 => hf.pres p _ (hi.pres p f h1)
       map_one' := LinearMap.ext fun f => Subtype.ext (by
         show of 1 (oi 1 f) = f
         rw [map_one, map_one]; rfl)
       map_mul' := fun p q => LinearMap.ext fun f => Subtype.ext (by
         show of (p * q) (oi (p * q) f) = of p (oi p (of q (oi q f)))
         rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hcomm q p _ (hi.pres q _ f.2)]) } :
      GA D S × GA D T →* Module.End ℂ (thetaSub ψ S T))
  have ho : ∀ p f, IsThetaFunO ψ S T f → om p f = of p (oi p f) := fun p f h1 => hom p ⟨f, h1⟩
  have hp : ∀ p f, IsThetaFunO ψ S T f → IsThetaFunO ψ S T (om p f) := fun p f h1 => by
    rw [ho p f h1]
    exact hf.pres p _ (hi.pres p f h1)
  have hfin : ∀ g ∈ GfC S, ∀ h ∈ GfC T, ∀ f, IsThetaFunO ψ S T f → om (g, h) f = of (g, h) f := fun g hg h hh f h1 => by
    rw [ho _ f h1, hi.triv g hg h hh f h1]
  have hinf : ∀ g ∈ GinfC S, ∀ h ∈ GinfC T, ∀ f, IsThetaFunO ψ S T f → om (g, h) f = oi (g, h) f :=
    fun g hg h hh f h1 => by rw [ho _ f h1, hf.triv g hg h hh _ (hi.pres _ f h1)]
  have hth := (GlobalTheory.HeisThetaLaws.heis_theta_laws D ψ hψ S T).1
  refine ⟨om, ⟨hψ, isHeckeChar_pow hη.1 _, isHeckeChar_pow hη.1 _, resEta_pow hη.2.2.1 _, resEta_pow hη.2.2.1 _, hp,
    fun g h u f h1 => ?_, fun γ hγ γ' hγ' f h1 => ?_, fun f h1 u => ?_, fun μ 𝓕 hμ h𝓕 p f h1 => ?_,
    fun e he g h hg hh x y hx hy => ?_⟩, fun v ε hv g h hg hh hst f h1 hfix => ?_,
    fun sS sT cS cT g hg h hh kS kT f h1 hv => ?_⟩
  · obtain ⟨a, ha, b, hb, k, hk, l, hl, e, -⟩ := exists_parts (g, h)
    obtain ⟨rfl, rfl⟩ : g = a * k ∧ h = b * l := Prod.ext_iff.1 e
    rw [actO_mul, e, map_mul, Module.End.mul_apply, Module.End.mul_apply, hfin k hk l hl _ (hth u f h1),
      hf.Heisenberg₂ k hk l hl u f h1, hfin k hk l hl f h1, hinf a ha b hb _ (hth _ _ (hf.pres _ f h1)),
      hi.Heisenberg₂ a ha b hb _ _ (hf.pres _ f h1), hinf a ha b hb _ (hf.pres _ f h1)]
  · rw [show ((γ, γ') : GA D S × GA D T) = (γ, 1) * (1, γ') by simp, map_mul, Module.End.mul_apply,
      ho _ _ (hp _ f h1), GlobalTheory.T.thetaDistribution_automorphy_source_group D ψ hψ S T θ hθ ΛS ΛT hS hT η hη of oi hf hi γ hγ _ (hp _ f h1), ho _ f h1]
    exact GlobalTheory.T.thetaDistribution_invariant_rationalTarget D ψ hψ S T θ hθ ΛS ΛT hS hT η hη of oi hf hi γ' hγ' f h1
  · simp only [ho _ f h1]
    exact continuous_product hψ hS hT hf hi h1 u
  · rw [ho p f h1, hf.unit μ 𝓕 hμ h𝓕 p _ (hi.pres p f h1), hi.unit μ 𝓕 hμ h𝓕 p f h1]
  · obtain ⟨r, hr, h2⟩ := hf.split e he g h hg hh x y hx hy
    refine ⟨r, hr, fun ℓ hℓ f h1 => ?_⟩
    rw [hfin g (mem_GfC_of_suppAt he hg) h (mem_GfC_of_suppAt he hh) f h1]
    exact h2 ℓ hℓ f h1
  · rw [hfin g (mem_GfC_of_supp (infPart_placeIdem hv.1) hg) h (mem_GfC_of_supp (infPart_placeIdem hv.1) hh) f h1]
    exact hf.inert v ε hv g h hg hh hst f h1 hfix
  · rw [hinf g hg h hh f h1]
    exact hi.vac sS sT cS cT g hg h hh kS kT f h1 hv
end GlobalTheory.WeilProduct
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ (S T : HSp D) (θ : InfFam D), IsInfFam θ → ∀ (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)), IsSelfDualC S ΛS → IsSelfDualC T ΛT → ∀ η, IsEtaTilde D η → ∃ om, IsWeilDatumO ψ S T (η ^ S.rank) (η ^ T.rank) om ∧ (∀ v ε, NonSplitAt D v ε → FixesVacAt ψ S T ΛS ΛT om v ε) ∧ VacCharPlus ψ θ S T om := by
  first | exact @GlobalTheory.WeilProduct.exists_weilDatum_etaTilde | exact GlobalTheory.WeilProduct.exists_weilDatum_etaTilde | (intros; apply GlobalTheory.WeilProduct.exists_weilDatum_etaTilde <;> assumption)
