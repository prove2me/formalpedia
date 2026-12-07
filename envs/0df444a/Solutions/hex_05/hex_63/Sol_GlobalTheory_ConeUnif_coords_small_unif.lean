-- Prove2me | solution 1 for GlobalTheory.ConeUnif.coords_small_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:23:32.982421+00:00
-- url     : https://prove2.me/submissions/dc0973e5-7003-4aa0-b386-8fed2003fb49

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c0.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAdelicSchwartzSpaceOfLevelCompactSchwartz
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_a6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdeleVectorAnnihilatorsCompactOpenBasis
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_82.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativelyCompactStabilizer
import Definitions.hex_f3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedAdelicLatticeClosure
import Definitions.hex_43.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactUnitarySchrodingerInvariance
import Theorems.hex_67.hex_d0.Thm_GlobalTheory_ConeUnif_exists_open_addSubgroup
import Theorems.hex_07.hex_40.Thm_GlobalTheory_ConeUnif_ef_mul
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ConeUnif
namespace GlobalTheory.ConeUnif
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    {n d n₁ d₁ : ℕ} (X : Spc F E n) (W : Spc F E d) (X₁ : Spc F E n₁) (W₁ : Spc F E d₁) (M : Model σ X W) (M₁ : Model σ X₁ W₁)
    (ι : Matrix (Fin n) (Fin n₁) E) (ι' : Matrix (Fin d) (Fin d₁) E) (K : Set (UA σ X.J)), IsCompact K →
    ∀ N ∈ 𝓝 (0 : (Fin n × Fin d → FiniteAdeleRing (𝓞 F) F) × (Fin n × Fin d → FiniteAdeleRing (𝓞 F) F)),
      ∃ U : AddSubgroup (Fin n₁ × Fin d₁ → FiniteAdeleRing (𝓞 F) F), IsOpen (U : Set (Fin n₁ × Fin d₁ → FiniteAdeleRing (𝓞 F) F)) ∧
        ∀ k ∈ K, ∀ η ∈ U, ∃ p ∈ N, M.co.e (mat k⁻¹ * (incM F ι * M₁.co.e.symm (0, fun i => pairA F 0 (η i)) * (incM F ι')ᵀ)) =
          (fun i => pairA F 0 (p.1 i), fun i => pairA F 0 (p.2 i)) := by
  intro F E _ _ _ _ _ σ n d n₁ d₁ X W X₁ W₁ M M₁ ι ι' K hK N hN
  haveI : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  haveI : IsModuleTopology (AF F) (AE F E) := ⟨rfl⟩
  haveI : IsTopologicalRing (AE F E) := IsModuleTopology.isTopologicalRing (AF F) _
  haveI hMt : ∀ a b : ℕ, IsModuleTopology (AF F) (Matrix (Fin a) (Fin b) (AE F E)) := fun a b =>
    inferInstanceAs (IsModuleTopology (AF F) (Fin a → Fin b → AE F E))
  have hc1 : Continuous M.co.e := by
    have := IsModuleTopology.continuous_of_linearMap (R := AF F) M.co.e.toLinearMap
    exact this
  have hc2 : Continuous M₁.co.e.symm := by
    have := IsModuleTopology.continuous_of_linearMap (R := AF F) M₁.co.e.symm.toLinearMap
    exact this
  have hsn : Continuous (fun a : AF F => a.2) := continuous_snd
  have hpa : Continuous (fun y : FiniteAdeleRing (𝓞 F) F => pairA F 0 y) := continuous_const.prodMk continuous_id
  have hm : Continuous fun g : UA σ X.J => mat g := Units.continuous_val.comp continuous_subtype_val
  have hmi : Continuous fun g : UA σ X.J => mat g⁻¹ := hm.comp continuous_inv
  let z : (Fin n₁ × Fin d₁ → FiniteAdeleRing (𝓞 F) F) → Matrix (Fin n₁) (Fin d₁) (AE F E) :=
    fun η => M₁.co.e.symm (0, fun i => pairA F 0 (η i))
  have hz : Continuous z := hc2.comp
    (continuous_const.prodMk (continuous_pi fun i => hpa.comp (continuous_apply i)))
  have hz0 : z 0 = 0 := by
    show M₁.co.e.symm (0, fun i => pairA F 0 0) = 0
    exact map_zero M₁.co.e.symm
  have hzf : ∀ η, pairA F 0 1 • z η = z η := by
    intro η
    show pairA F 0 1 • M₁.co.e.symm (0, fun i => pairA F 0 (η i)) = M₁.co.e.symm (0, fun i => pairA F 0 (η i))
    rw [← map_smul]
    congr 1
    refine Prod.ext (smul_zero _) (funext fun i => ?_)
    exact ef_mul F _
  let out : (Fin n₁ × Fin d₁ → FiniteAdeleRing (𝓞 F) F) × UA σ X.J →
      (Fin n × Fin d → AF F) × (Fin n × Fin d → AF F) :=
    fun q => M.co.e (mat q.2⁻¹ * (incM F ι * z q.1 * (incM F ι')ᵀ))
  have hout : Continuous out := hc1.comp ((hmi.comp continuous_snd).matrix_mul
    ((continuous_const.matrix_mul (hz.comp continuous_fst)).matrix_mul continuous_const))
  have houtf : ∀ q, pairA F 0 1 • out q = out q := by
    intro q
    show pairA F 0 1 • M.co.e (mat q.2⁻¹ * (incM F ι * z q.1 * (incM F ι')ᵀ)) =
      M.co.e (mat q.2⁻¹ * (incM F ι * z q.1 * (incM F ι')ᵀ))
    rw [← map_smul, ← Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.mul_smul, hzf]
  let p : (Fin n₁ × Fin d₁ → FiniteAdeleRing (𝓞 F) F) × UA σ X.J →
      (Fin n × Fin d → FiniteAdeleRing (𝓞 F) F) × (Fin n × Fin d → FiniteAdeleRing (𝓞 F) F) :=
    fun q => (fun i => ((out q).1 i).2, fun i => ((out q).2 i).2)
  have hp : Continuous p :=
    (continuous_pi fun i => hsn.comp ((continuous_apply i).comp (continuous_fst.comp hout))).prodMk
      (continuous_pi fun i => hsn.comp ((continuous_apply i).comp (continuous_snd.comp hout)))
  have hp0 : ∀ k, p (0, k) = 0 := by
    intro k
    have h0 : out (0, k) = 0 := by
      show M.co.e (mat k⁻¹ * (incM F ι * z 0 * (incM F ι')ᵀ)) = 0
      rw [hz0, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero, map_zero]
    show ((fun i => ((out (0, k)).1 i).2, fun i => ((out (0, k)).2 i).2) : _ × _) = 0
    rw [h0]
    rfl
  have hev : ∀ᶠ η in 𝓝 (0 : Fin n₁ × Fin d₁ → FiniteAdeleRing (𝓞 F) F), ∀ k ∈ K, p (η, k) ∈ N := by
    refine hK.eventually_forall_of_forall_eventually fun k _ => ?_
    refine hp.continuousAt.preimage_mem_nhds ?_
    rw [hp0]; exact hN
  obtain ⟨U, hUo, hU⟩ := exists_open_addSubgroup F _ hev
  refine ⟨U, hUo, fun k hk η hη => ⟨p (η, k), hU η hη k hk, ?_⟩⟩
  show out (η, k) = _
  rw [← houtf]
  exact Prod.ext (funext fun i => ef_mul F _) (funext fun i => ef_mul F _)
end GlobalTheory.ConeUnif
