-- Prove2me | Definitions.hex_f8.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_WKTensFockGenSub
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_WKTensFockGenSub
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-30T16:43:27.517523+00:00
-- url     : https://prove2.me/theorems/f8a39dba-980b-5a95-8cee-ffa1b6db907d
-- title:
--   WKTens Fock Gen Sub
-- statement:
--   Definitions and structural lemmas for WKTens Fock Gen Sub, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/WKTensFockGenSub.lean

import Definitions.hex_4f.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TsubValInjective
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a5.hex_07.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_wK_dOp__85d58b337d8c
import Theorems.hex_28.hex_c7.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_ff_cmFock_apply
import Theorems.hex_85.hex_1a.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_ff_mul
import Theorems.hex_ed.hex_52.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_ff_one
import Theorems.hex_ea.hex_07.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_generatedSub_stable
import Theorems.hex_c1.hex_00.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_kset_conjTranspose
import Theorems.hex_10.hex_45.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_sigD_E
import Theorems.hex_a5.hex_63.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_wK_dOp
import Theorems.hex_a5.hex_08.Thm_ReciprocityTheory_ChartRestriction_DS_mem_physicalSubspace_iff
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
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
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
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open Finset Matrix
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
theorem ff_cmFock_nonphys {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Kset ε) {j b : Fin n}
    (hjb : ¬(ε j = true ∧ ε b = false)) (f : Fock n) : cmFock j b (ff ε k f) = ff ε k (cmFock j b f) := by
  have hk' : kᴴ ∈ Kset ε := kset_conjTranspose hk
  have hkk : kᴴ * k = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').1 hk.1
  have hkk' : k * kᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff).1 hk.1
  have hcomm : ∀ g : Fock n, ff ε kᴴ (cmFock j b g) = cmFock j b (ff ε kᴴ g) := by
    intro g
    rw [ff_cmFock_apply hk' j b g, Finset.sum_eq_single (j, b)]
    · simp [adMat, IsPhys, hjb]
    · intro z _ hz
      have : adMat ε kᴴ z (j, b) = 0 := by
        unfold adMat
        by_cases h1 : IsPhys ε z
        · rw [if_pos h1, if_neg (show ¬IsPhys ε (j, b) from hjb)]
        · rw [if_neg h1, if_neg hz]
      rw [this, star_zero, zero_smul]
    · simp
  have h1 : ff ε kᴴ (ff ε k f) = f := by
    rw [← AlgHom.comp_apply, ← ff_mul hk' hk, hkk, ff_one, AlgHom.id_apply]
  have h2 : ∀ g : Fock n, ff ε k (ff ε kᴴ g) = g := by
    intro g
    rw [← AlgHom.comp_apply, ← ff_mul hk hk', hkk', ff_one, AlgHom.id_apply]
  have := congrArg (ff ε k) (hcomm (ff ε k f))
  rw [h1, h2] at this
  exact this
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
theorem cmT_wK (hD : IsDerivedOn ε σ D E) {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Kset ε) {j b : Fin n}
    (hjb : ¬(ε j = true ∧ ε b = false)) :
    cmT (N := D) j b ∘ₗ wK hD hk = wK hD hk ∘ₗ cmT j b := by
  apply TensorProduct.ext'
  intro v f
  simp only [LinearMap.comp_apply, wK, cmT, TensorProduct.map_tmul, LinearMap.id_apply,
    AlgHom.toLinearMap_apply, ff_cmFock_nonphys hk hjb]
theorem wK_physSub (hD : IsDerivedOn ε σ D E) {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Kset ε)
    {y : TensorProduct ℂ D (Fock n)} (hy : y ∈ physicalSubspace ε) : wK hD hk y ∈ physicalSubspace ε := by
  rw [mem_physicalSubspace_iff] at hy ⊢
  intro j b hjb
  have := LinearMap.congr_fun (cmT_wK hD hk hjb) y
  simp only [LinearMap.comp_apply] at this
  rw [this, hy j b hjb, map_zero]
theorem sigD_genSub (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E) {V : Submodule ℂ D}
    (hVK : ∀ k ∈ Kset ε, ∀ v ∈ V, ∃ w ∈ V, (w : H) = σ k v) {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Kset ε)
    {v : D} (hv : v ∈ genSub E V) : sigD hD hk v ∈ genSub E V := by
  let T : Submodule ℂ D := (genSub E V).comap (sigD hD hk)
  have hVG : V ≤ genSub E V := fun v hv => Submodule.mem_sInf.2 fun T hT => hT.1 hv
  have hT : genSub E V ≤ T := by
    refine sInf_le ⟨fun x hx => ?_, fun a b x hx => ?_⟩
    · obtain ⟨w, hw, hweq⟩ := hVK k hk x hx
      have : sigD hD hk x = w := Subtype.ext hweq.symm
      show sigD hD hk x ∈ genSub E V
      rw [this]
      exact hVG hw
    · show sigD hD hk (E a b x) ∈ genSub E V
      rw [sigD_E hσ hD hk a b x, actM]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply]
      exact Submodule.sum_mem _ fun c _ => Submodule.sum_mem _ fun d _ =>
        Submodule.smul_mem _ _ (generatedSub_stable E V c d hx)
  exact hT hv
theorem wK_tensFock_genSub (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E) {V : Submodule ℂ D}
    (hVK : ∀ k ∈ Kset ε, ∀ v ∈ V, ∃ w ∈ V, (w : H) = σ k v) {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Kset ε)
    {y : TensorProduct ℂ D (Fock n)} (hy : y ∈ tensFock (genSub E V)) : wK hD hk y ∈ tensFock (genSub E V) := by
  obtain ⟨x, rfl⟩ := hy
  let sG : genSub E V →ₗ[ℂ] genSub E V := (sigD hD hk).restrict fun v hv => sigD_genSub hσ hD hVK hk hv
  refine ⟨TensorProduct.map sG (ff ε k).toLinearMap x, ?_⟩
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
  show _ = (TensorProduct.map (sigD hD hk) (ff ε k).toLinearMap ∘ₗ
    TensorProduct.map (genSub E V).subtype LinearMap.id) x
  rw [← TensorProduct.map_comp]
  rfl
theorem wK_KK (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E) {V : Submodule ℂ D}
    (hVK : ∀ k ∈ Kset ε, ∀ v ∈ V, ∃ w ∈ V, (w : H) = σ k v) (k : Matrix (Fin n) (Fin n) ℂ) (hk : k ∈ Kset ε) :
    ∀ y ∈ LinearMap.ker (dOp ε (eT E) cpT + dOp' ε (eT E) cmT) ⊓ tensFock (genSub E V) ⊓ physicalSubspace ε,
      wK hD hk y ∈ LinearMap.ker (dOp ε (eT E) cpT + dOp' ε (eT E) cmT) ⊓ tensFock (genSub E V) ⊓ physicalSubspace ε := by
  rintro y ⟨⟨hyD, hyT⟩, hyP⟩
  refine ⟨⟨?_, wK_tensFock_genSub hσ hD hVK hk hyT⟩, wK_physSub hD hk hyP⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker] at hyD ⊢
  have h1 := LinearMap.congr_fun (wK_dOp hσ hD hk) y
  have h2 := LinearMap.congr_fun (wK_dOp' hσ hD hk) y
  simp only [Module.End.mul_apply] at h1 h2
  rw [LinearMap.add_apply, ← h1, ← h2, ← map_add, ← LinearMap.add_apply, hyD, map_zero]
end ReciprocityTheory.ChartRestriction.DS.TRGap


