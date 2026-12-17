-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_EGlue_TensorOne_typeH_ap__0929edbecce5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:32:48.854754+00:00
-- url     : https://prove2.me/submissions/00728a3a-3a86-470f-96e4-47f6b9d04322

import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_c2.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalProdSpan
import Definitions.hex_4d.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairFirstStep
import Theorems.hex_32.hex_47.Thm_GlobalTheory_CompanionTheory_EGlue_TensorOne_mem_of_separating
import Theorems.hex_9d.hex_53.Thm_GlobalTheory_CompanionTheory_EGlue_TensorOne_sl_val
import Theorems.hex_01.hex_ed.Thm_P2M_GlobalTheory_CompanionTheory_EGlue_TensorOne_ap__mul_eca056d687e5
import Theorems.hex_04.hex_e6.Thm_P2M_GlobalTheory_CompanionTheory_EGlue_TensorOne_ap__translate_4af3a7bc68b5
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_4b.hex_b0.Thm_GlobalTheory_Chain_LiftReg_Tame_comp
import Theorems.hex_27.hex_48.Thm_GlobalTheory_CompanionTheory_LimV_finiteDimensional_prodSpan_of_fd
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_f8.hex_c1.Thm_GlobalTheory_FockAnalytic_OneStep_comp
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_06.hex_f0.Thm_GlobalTheory_SmVec_GelfScalar_LinAdjOn_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_a5.hex_bb.Thm_GlobalTheory_TypeSum_IsAvg_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_5f.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_I2_TorusAtDataPf_proj
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EGlue GlobalTheory.CompanionTheory.EGlue.TensorOne
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
variable {U₁ : Submodule ℂ (Sm E a)} {U₂ : Submodule ℂ (Sm E b)}
namespace GlobalTheory.CompanionTheory.EGlue.TensorOne
theorem _root_.solution (hS : PairSlices) {K₁ : Subgroup (GL (Fin a) (Af E))} {K₂ : Subgroup (GL (Fin b) (Af E))}
    {W₁ : Submodule ℂ (Kinf E a → ℂ)} {W₂ : Submodule ℂ (Kinf E b → ℂ)} (hW₁ : FiniteDimensional ℂ W₁)
    (hW₂ : FiniteDimensional ℂ W₂) (T : Sm E a →ₗ[ℂ] Sm E a) (hT : ∀ o, ∀ ψ ∈ U₁, T (act o ψ) = act o (T ψ))
    {F : H E a b → ℂ} (hF : F ∈ pairSpace U₁ U₂) (hty : TypeH K₁ K₂ W₁ W₂ F) : TypeH K₁ K₂ W₁ W₂ (ap₁ T F) := by
  refine ⟨fun u₁ h₁ u₂ h₂ x => ?_, fun x => ?_⟩
  · rw [ap₁_translate hS T hT hF (.fin u₁) _ _ (fun _ _ => rfl)]
    have e : (fun y => F (y * (finGL E a u₁, finGL E b u₂))) = F := funext (hty.1 u₁ h₁ u₂ h₂)
    rw [e]
  · have hD := GlobalTheory.CompanionTheory.LimV.finiteDimensional_prodSpan_of_fd W₁ W₂ hW₁ hW₂
    let s : Kinf E a × Kinf E b → Sm E a :=
      fun k => act (.cpt k.1) (sl₁ F (x.2 * infGL E b (Unitary.toUnits k.2)))
    let ev : GA E a → Sm E a →ₗ[ℂ] ℂ := fun y => (LinearMap.proj y).comp (Sm E a).subtype
    have hs : ∀ y, (fun k => ev y (s k)) ∈ GlobalTheory.CompanionTheory.LimV.prodSpan W₁ W₂ := fun y => by
      have e : (fun k => ev y (s k)) = fun k : Kinf E a × Kinf E b =>
          F ((y, x.2) * (infGL E a (Unitary.toUnits k.1), infGL E b (Unitary.toUnits k.2))) :=
        funext fun k => sl_val hS hF _ _
      rw [e]
      exact hty.2 (y, x.2)
    have h := mem_of_separating _ hD s ev (fun v hv => Subtype.ext (funext hv)) hs ((ev x.1).comp T)
    have e : (fun k : Kinf E a × Kinf E b =>
        ap₁ T F (x * (infGL E a (Unitary.toUnits k.1), infGL E b (Unitary.toUnits k.2)))) =
        fun k => ((ev x.1).comp T) (s k) :=
      funext fun k => ap₁_mul hS T hT hF (.cpt k.1) _ _ (fun _ _ => rfl) x
    rw [e]
    exact h
end GlobalTheory.CompanionTheory.EGlue.TensorOne
