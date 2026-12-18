-- Prove2me | solution 1 for GlobalTheory.ThKAdm.finiteDimensional_span_thetaIntegrals
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T04:29:15.467567+00:00
-- url     : https://prove2.me/submissions/cf4a58ff-1fd7-4bd8-a1bf-ee7acb042c13

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemFinPt
import Definitions.hex_83.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTranspAlt
import Definitions.hex_af.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedDataLocalIdentityInfStatement
import Definitions.hex_8d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedRepLocalFactorFirstStatement
import Definitions.hex_3c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedRepLocalFactorSecond
import Definitions.hex_04.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedRepLocalFactorThirdStatement
import Definitions.hex_c8.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedThetaDescentSmooth
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_92.hex_6b.Thm_GlobalTheory_T_matched_data_local_identity_inf
import Theorems.hex_67.hex_76.Thm_GlobalTheory_T_matched_rep_local_factor_first
import Theorems.hex_52.hex_01.Thm_GlobalTheory_T_matched_rep_local_factor_second
import Theorems.hex_ec.hex_62.Thm_GlobalTheory_T_modelI_mem_range_kinf_equivariant_map
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThKAdm
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
namespace GlobalTheory.ThKAdm
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E) (a a' : ℕ) (G : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Geo σ a a') (X : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Chars F E) (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V G.W) (om' : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V' G.W) (R : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.RealMaps F a a') (Rf : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.FinMaps F a a'), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsMatched B G X om om' R Rf → ∀ (L : Subgroup (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UA σ G.W.J)), GlobalTheory.ThKAdm.IsLevel G.W L → ∀ (m : ℕ) (τ : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UA σ G.W.J → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))), GlobalTheory.ThKAdm.IsKRep B τ → FiniteDimensional ℂ (Submodule.span ℂ (G.M'.I om' '' {Ψ | Ψ ∈ (GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁) ∧ (∀ l ∈ L, om' (1, l) Ψ = Ψ) ∧ GlobalTheory.ThKAdm.HasTypes B om' τ Ψ})) := by
  intro hKP F E _ _ _ _ _ σ B a a' G X om om' R Rf hM L hL m τ hτ
  obtain ⟨I, g, e, hg, hT⟩ := GlobalTheory.T.matched_data_local_identity_inf hKP F E σ B a a' G X om om' R Rf hM L hL
  obtain ⟨N, c, hc⟩ := GlobalTheory.T.matched_rep_local_factor_second hKP F E σ B a a' G X om om' R Rf hM L hL I g e hg hT
  obtain ⟨hU, hK⟩ := GlobalTheory.T.modelI_mem_range_kinf_equivariant_map hKP F E σ B a a' G X om om' R Rf hM L hL m τ hτ I g e hg hT
  have hfin := hKP.automorphicFormsFiniteUnitary I g hg N c (EuclideanSpace ℂ (Fin m)) _ hU
  let Φ : (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UA σ G.W.J → ℂ) →ₗ[ℂ] (I.GA → ℂ) := LinearMap.funLeft ℂ ℂ e
  have hinj : Function.Injective Φ := LinearMap.funLeft_injective_of_surjective _ _ _ hT.surj
  set P := Submodule.span ℂ (G.M'.I om' '' {Ψ | Ψ ∈ (GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁) ∧
    (∀ l ∈ L, om' (1, l) Ψ = Ψ) ∧ GlobalTheory.ThKAdm.HasTypes B om' τ Ψ}) with hP
  have hle : P.map Φ ≤ Submodule.span ℂ {f : I.GA → ℂ | GlobalTheory.Dec.IsSmoothMG I g f ∧
      (∀ v m x, (GlobalTheory.Dec.zOp I v m)^[N v m] f x = ∑ i, c v m i * (GlobalTheory.Dec.zOp I v m)^[i.val] f x) ∧
      ∃ T : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] (I.GA → ℂ), (∀ (k : GlobalTheory.Dec.Kinf I) w x,
        T (τ (e (fun v => (k v : Formalism.REAL.UJ (I.ε v)), 1)) w) x = T w (x * (fun v => (k v : Formalism.REAL.UJ (I.ε v)), 1))) ∧
        f ∈ LinearMap.range T} := by
    rw [hP, Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨Ψ, hΨ, rfl⟩, rfl⟩
    exact ⟨GlobalTheory.T.matched_rep_local_factor_first hKP F E σ B a a' G X om om' R Rf hM L hL I g e hg hT Ψ hΨ.1 hΨ.2.1, hc Ψ hΨ.1,
      hK Ψ hΨ.1 hΨ.2.2⟩
  haveI : FiniteDimensional ℂ (P.map Φ) := by haveI := hfin; exact Submodule.finiteDimensional_of_le hle
  exact LinearEquiv.finiteDimensional (Submodule.equivMapOfInjective Φ hinj P).symm
end GlobalTheory.ThKAdm
