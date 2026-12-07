-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.GFac.whI_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:24:41.387944+00:00
-- url     : https://prove2.me/submissions/ec09b025-953b-4a33-a445-a95660db825a

import Definitions.hex_36.hex_3b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_TupSplit
import Definitions.hex_f6.hex_fc.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_AlgebraMapMemIntE
import Definitions.hex_65.hex_aa.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_EvalVSingleVSame
import Definitions.hex_cd.hex_26.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_TrPairGramFE
import Definitions.hex_fe.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BasicCharacterLocalComponent
import Definitions.hex_3d.hex_9c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_SelfDualMeasureLatticeOne
import Theorems.hex_27.hex_34.Thm_PositivityTheory_SiegelWeilFormula_GFac_cpow_mul_prod
import Theorems.hex_52.hex_87.Thm_PositivityTheory_SiegelWeilFormula_GFac_self_dual_measure_lattice_one
import Theorems.hex_ae.hex_3b.Thm_PositivityTheory_SiegelWeilFormula_GFac_psiT_split
import Theorems.hex_5b.hex_e5.Thm_PositivityTheory_SiegelWeilFormula_GFac_jt_split
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_02.hex_e5.Thm_PositivityTheory_SiegelWeilFormula_GFac_eventually_good
import Theorems.hex_03.hex_51.Thm_PositivityTheory_SiegelWeilFormula_GFac_hermInf_val
import Theorems.hex_d9.hex_14.Thm_PositivityTheory_SiegelWeilFormula_GFac_hermV_val
import Theorems.hex_68.hex_76.Thm_PositivityTheory_SiegelWeilFormula_GFac_herm_entries
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.GFac
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.Rg.Sw Filter
open PositivityTheory.SiegelWeilFormula.Gen
open GlobalTheory.CompanionTheory.SiegelND.Coef (hermInf hermFin hermV latH intH)
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.SiegelWeilFormula.GFac
theorem _root_.solution (σ : E →ₐ[F] E) (hCM : IsCMExt F E σ) (M n d : ℕ) (J : Matrix (Fin M) (Fin M) E) (hJ : IsHermND σ J)
    (T : Matrix (Fin n) (Fin n) E) (bs : Module.Basis (Fin d) F E) (ψ : AddChar (AF F) ℂ) (hψ : IsCharAF F ψ)
    {ι : Type} [Fintype ι] (θ : ι → (Ainf F ⊗[F] E →+* ℂ)) (l : ι → ℝ) (fr : ι → GL (Fin M) ℂ) (g : ι → GL (Fin n) ℂ)
    (P : ι → PX M n) (lam : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fin n → Fv F v ⊗[F] E))
    (L₁ L₂ : ∀ v : HeightOneSpectrum (𝓞 F), AddSubgroup (Fin n → Fv F v ⊗[F] E))
    (Φ : (Fin n → Fin M → AF F ⊗[F] E) → ℂ) (Φf : (Fin n → Fin M → Af F ⊗[F] E) → ℂ)
    (Φv : ∀ v : HeightOneSpectrum (𝓞 F), (Fin n → Fin M → Fv F v ⊗[F] E) → ℂ)
    (μ : Measure (Fin n → Fin M → AF F ⊗[F] E))
    (haar : ∀ v, (lam v).IsAddHaarMeasure) (co : ∀ v, IsCO (L₁ v) ∧ IsCO (L₂ v))
    (std : ∀ᶠ v in cofinite, (L₁ v : Set (Fin n → Fv F v ⊗[F] E)) = latO bs v ∧ (L₂ v : Set (Fin n → Fv F v ⊗[F] E)) = latO bs v)
    (pure : IsPureFin bs Φf Φv) (prod : IsProdInfFin Φ (phiInf θ l fr g P) Φf) (sdW : SdW F E σ M J (AF F) ψ n μ)
    (μi : Measure (Fin n → Fin M → Ainf F ⊗[F] E)) (hμi : SdW F E σ M J (Ainf F) (psiInf F ψ) n μi)
    (μv : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fin n → Fin M → Fv F v ⊗[F] E))
    (hμv : ∀ v, SdW F E σ M J (Fv F v) (psiV F ψ v) n (μv v)) (z : ℂ) :
    ∃ S₁ : Finset (HeightOneSpectrum (𝓞 F)), ∀ S, S₁ ⊆ S → ∀ b ∈ UH σ bs n S,
      whI (AF F) σ J ψ μ Φ (nuA θ g lam L₁ L₂) (T.map (inclR (AF F))) z b =
        whI (Ainf F) σ J (psiInf F ψ) μi (phiInf θ l fr g P) (nuInf θ g) (T.map (inclR (Ainf F))) z (hermInf σ b) *
        ∏ v ∈ S, whI (Fv F v) σ J (psiV F ψ v) (μv v) (Φv v) (nu2 (lam v) (L₁ v) (L₂ v)) (T.map (inclR (Fv F v))) z
          (hermV σ v (hermFin σ b)) := by
  classical
  obtain ⟨S1, h1⟩ := jt_split σ hCM M n d J hJ T bs ψ hψ θ l fr g P Φ Φf Φv μ pure prod sdW μi hμi μv hμv
  obtain ⟨S2, h2⟩ := psiT_split σ hCM bs J T ψ hψ
  have hfing := Filter.eventually_cofinite.1 (eventually_good σ hCM bs J T)
  have hstd := Filter.eventually_cofinite.1 std
  refine ⟨S1 ∪ S2 ∪ hfing.toFinset ∪ hstd.toFinset, fun S hS b hb => ?_⟩
  have hS1 : S1 ⊆ S := fun v hv => hS (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv)))
  have hS2 : S2 ⊆ S := fun v hv => hS (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hv)))
  have hgood : ∀ v, v ∉ S → Good σ bs J T v := fun v hv => by
    by_contra h
    exact hv (hS (Finset.mem_union_left _ (Finset.mem_union_right _ (hfing.mem_toFinset.2 h))))
  have hL : ∀ v, v ∉ S → (L₁ v : Set (Fin n → Fv F v ⊗[F] E)) = latO bs v ∧
      (L₂ v : Set (Fin n → Fv F v ⊗[F] E)) = latO bs v := fun v hv => by
    by_contra h
    exact hv (hS (Finset.mem_union_right _ (hstd.mem_toFinset.2 h)))
  have hbv : ∀ v, v ∉ S → hermV σ v (hermFin σ b) ∈ latH σ bs v n := fun v hv => hb v hv
  have hnu : nuA θ g lam L₁ L₂ (b : Matrix (Fin n) (Fin n) (AF F ⊗[F] E)) =
      nuInf θ g (hermInf σ b : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)) *
        ∏ v ∈ S, nu2 (lam v) (L₁ v) (L₂ v) (hermV σ v (hermFin σ b) : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) := by
    unfold nuA
    rw [hermInf_val]
    congr 1
    rw [finprod_eq_prod_of_mulSupport_subset]
    · exact Finset.prod_congr rfl fun v _ => by rw [hermV_val]
    · intro v hv
      by_contra hvS
      apply hv
      show nu2 (lam v) (L₁ v) (L₂ v) (matV v (b : Matrix (Fin n) (Fin n) (AF F ⊗[F] E))) = 1
      rw [← hermV_val]
      exact self_dual_measure_lattice_one σ bs J T v (hgood v hvS) (lam v) (haar v) (L₁ v) (L₂ v) (co v).1 (hL v hvS).1 (hL v hvS).2 _
        (herm_entries σ hCM bs J T v (hgood v hvS) _ (hbv v hvS))
  unfold whI
  rw [hnu, cpow_mul_prod _ S (fun v => nu2 (lam v) (L₁ v) (L₂ v)
      (hermV σ v (hermFin σ b) : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E))) (fun v _ => ENNReal.toReal_nonneg), h1 S hS1 b hb, h2 S hS2 b hb,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring
end PositivityTheory.SiegelWeilFormula.GFac
