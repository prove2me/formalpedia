-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IsoTypes.finiteDimensional_types
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:26:46.224513+00:00
-- url     : https://prove2.me/submissions/a70710a1-6132-4a1f-a1e5-119952a4474e

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_2d.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryKTypeFiniteStatement
import Definitions.hex_19.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalConvolutionCompactStatement
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_6a.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNonnegBump
import Definitions.hex_1b.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalKTypeFinite
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_7f.hex_fb.Thm_Formalism_IndefR_FWT_RhoIs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_50.hex_e6.Thm_GlobalTheory_AutMult_inner_eq_zero_of_not_uEquiv
import Theorems.hex_df.hex_a1.Thm_GlobalTheory_AutMult_isIrrUnitary_rep
import Theorems.hex_42.hex_b0.Thm_GlobalTheory_AutMult_isoPart_le
import Theorems.hex_2a.hex_39.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_completeSpace
import Theorems.hex_53.hex_38.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_starProjection_apply
import Theorems.hex_77.hex_b2.Thm_GlobalTheory_CMVal_ExpAt_unique
import Theorems.hex_c8.hex_b5.Thm_GlobalTheory_CMVal_IsHeckeL_unique
import Theorems.hex_bf.hex_2a.Thm_GlobalTheory_CMVal_IsLatSum_unique
import Theorems.hex_f3.hex_1c.Thm_GlobalTheory_CMVal_IsToricSum_unique
import Theorems.hex_2b.hex_e4.Thm_GlobalTheory_CuspRep_CG_HasSat_unique
import Theorems.hex_42.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_unique
import Theorems.hex_82.hex_92.Thm_GlobalTheory_CuspRep_CuspidalL2GL_IsFinitePartOf_unique
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_Dec_IsFdegG_unique
import Theorems.hex_cf.hex_0b.Thm_GlobalTheory_Dec_IsOpOf_unique
import Theorems.hex_7c.hex_43.Thm_GlobalTheory_DiscreteSum_EnoughCompact_exists_irred_le
import Theorems.hex_34.hex_32.Thm_GlobalTheory_DiscreteSum_EnoughCompact_multIn_lt
import Theorems.hex_85.hex_0d.Thm_GlobalTheory_DiscreteSum_exists_isHilbertSum
import Theorems.hex_9d.hex_52.Thm_GlobalTheory_DiscreteSum_multIn_eq_ncard
import Theorems.hex_a3.hex_2c.Thm_GlobalTheory_LFun_HasSatGL_unique
import Theorems.hex_f6.hex_57.Thm_GlobalTheory_LFun_IsCont_unique
import Theorems.hex_25.hex_08.Thm_GlobalTheory_LFun_IsSatVecGL_unique
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_a1.hex_9e.Thm_GlobalTheory_LGrp_HasGJValue_unique
import Theorems.hex_d3.hex_30.Thm_GlobalTheory_LGrp_HasGJ_unique
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_52.hex_17.Thm_GlobalTheory_LocGL_IsCosocle_unique
import Theorems.hex_1d.hex_75.Thm_GlobalTheory_LocGL_IsLSeg_unique
import Theorems.hex_0c.hex_4f.Thm_GlobalTheory_LocGL_IsSocle_unique
import Theorems.hex_ac.hex_e8.Thm_GlobalTheory_LocGL_IsZSeg_unique
import Theorems.hex_fe.hex_08.Thm_GlobalTheory_Orb_IsCharFn_unique
import Theorems.hex_8b.hex_6c.Thm_GlobalTheory_Orb_IsQuotMeasure_unique
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_1a.hex_31.Thm_GlobalTheory_RealInd_IsIndModel_unique
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_RestrMeas_IsHaarProd_unique
import Theorems.hex_63.hex_32.Thm_GlobalTheory_SchurProjCompare_IsCyclic_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutMult
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IsoTypes
variable {G K : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {ρ : G →* (K →L[ℂ] K)}
namespace GlobalTheory.CompanionTheory.IsoTypes
theorem _root_.solution (hρ : IsUnitaryRep ρ) (hc : EnoughCompact ρ)
    (hiso : ∀ W (hW : IsIrredSubrep ρ W), isoPart hW.1.rep ρ ⊤ = ⊤)
    {C V : Type} [Group C] [AddCommGroup V] [Module ℂ V] (j : C →* G) (τ : Representation ℂ C V)
    (hfd : ∀ W (hW : IsIrredSubrep ρ W), FiniteDimensional ℂ ↥(⨆ (T : V →ₗ[ℂ] W)
      (_ : ∀ k w, T (τ k w) = hW.1.rep (j k) (T w)), LinearMap.range T : Submodule ℂ W)) :
    FiniteDimensional ℂ ↥(⨆ (T : V →ₗ[ℂ] K) (_ : ∀ k w, T (τ k w) = ρ (j k) (T w)),
      LinearMap.range T : Submodule ℂ K) := by
  classical
  obtain ⟨ι, W, hW, hs⟩ := exists_isHilbertSum hρ fun _ => hc.exists_irred_le hρ
  have hcomp : ∀ i, CompleteSpace (W i) := fun i => (hW i).1.completeSpace
  have hfin : Finite ι := by
    by_cases hne : Nonempty ι
    · obtain ⟨i0⟩ := hne
      have hπ := isIrrUnitary_rep hρ (hW i0)
      have hset := (multIn_eq_ncard hρ hπ (hc.multIn_lt hρ hπ) hW hs).1
      have huniv : {i | IsCopy (hW i0).1.rep ρ (W i)} = Set.univ := Set.eq_univ_of_forall fun i => by
        refine ⟨(hW i).1, ?_⟩
        by_contra hn
        have hπi := isIrrUnitary_rep hρ (hW i)
        have hS : (W i).subtypeL ∈ homIn (hW i).1.rep ρ ⊤ := mem_homIn_top.2 fun _ _ => rfl
        have hle : isoPart (hW i0).1.rep ρ ⊤ ≤ (W i)ᗮ :=
          isoPart_le (Submodule.isClosed_orthogonal _) fun T hT x =>
            (Submodule.mem_orthogonal _ _).2 fun u hu =>
              inner_eq_zero_of_not_uEquiv hπ hπi hρ hn hT hS x ⟨u, hu⟩
        rw [hiso _ (hW i0), top_le_iff, Submodule.orthogonal_eq_top_iff] at hle
        exact (hW i).2.1 hle
      exact Set.finite_univ_iff.1 (huniv ▸ hset)
    · haveI := not_nonempty_iff.1 hne
      infer_instance
  have := Fintype.ofFinite ι
  have hsum : ∀ x : K, ∑ i, (W i).starProjection x = x := fun x => by
    refine hs.OrthogonalFamily.sum_projection_of_mem_iSup x ?_
    have h1 := hs.hasSum_linearIsometryEquiv_symm (hs.linearIsometryEquiv x)
    rw [LinearIsometryEquiv.symm_apply_apply] at h1
    rw [h1.unique (hasSum_fintype _)]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i (Subtype.prop _)
  let Q : ι → Submodule ℂ K := fun i => (⨆ (T : V →ₗ[ℂ] W i)
    (_ : ∀ k w, T (τ k w) = (hW i).1.rep (j k) (T w)), LinearMap.range T : Submodule ℂ (W i)).map (W i).subtype
  have hQ : ∀ i, FiniteDimensional ℂ (Q i) := fun i => by
    have := hfd _ (hW i)
    infer_instance
  refine Submodule.finiteDimensional_of_le (S₂ := ⨆ i, Q i) (iSup₂_le fun T hT => ?_)
  rintro _ ⟨w, rfl⟩
  rw [← hsum (T w)]
  refine Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ?_
  let Ti : V →ₗ[ℂ] W i := LinearMap.codRestrict (W i) ((W i).starProjection.toLinearMap ∘ₗ T)
    fun w => (W i).starProjection_apply_mem _
  refine ⟨Ti w, Submodule.mem_iSup_of_mem Ti (Submodule.mem_iSup_of_mem (fun k w => Subtype.ext ?_) ⟨w, rfl⟩), rfl⟩
  change (W i).starProjection (T (τ k w)) = ρ (j k) ((W i).starProjection (T w))
  rw [hT, (hW i).1.starProjection_apply hρ]
end GlobalTheory.CompanionTheory.IsoTypes
