-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockSlices.act_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:54:20.148604+00:00
-- url     : https://prove2.me/submissions/c3dec60c-12ae-476f-979b-a0b5f62c8d20

import Definitions.hex_d3.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PBlocksSl
import Definitions.hex_1a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CapelliDetDiagonalBlockActsByInfinitesimalCharac
import Definitions.hex_e4.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliLeviFactorizationSum
import Definitions.hex_f9.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAuxiliaryStatementB
import Definitions.hex_e8.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFiniteFormsGLSingleCharSpanMem
import Definitions.hex_51.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenericFiniteByInduction
import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_d5.hex_71.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_ActFinApply
import Theorems.hex_c8.hex_ba.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_BlockSlices_act_fin_apply
import Theorems.hex_b3.hex_d7.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_BlockSlices_act_cpt_apply
import Theorems.hex_42.hex_c3.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_BlockSlices_mem_LS_of
import Theorems.hex_13.hex_dc.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_BlockSlices_upd0
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_1f.hex_a3.Thm_GlobalTheory_BlockCap_restrLin_lie
import Theorems.hex_da.hex_fd.Thm_GlobalTheory_CompanionTheory_CTFin_CapFactor_lev_eq_leviEmb
import Theorems.hex_a1.hex_ab.Thm_GlobalTheory_CompanionTheory_CTFin_CapFactor_two_sum
import Theorems.hex_40.hex_70.Thm_GlobalTheory_CompanionTheory_CTFin_Slice1_infGL_levK
import Theorems.hex_0e.hex_10.Thm_GlobalTheory_CompanionTheory_CTFin_Slice1_lev_finGL
import Theorems.hex_26.hex_be.Thm_GlobalTheory_CompanionTheory_CTFin_Slice1_lev_mul_one
import Theorems.hex_56.hex_ce.Thm_GlobalTheory_CompanionTheory_CTFin_Slice2_lev_finGL
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_13.hex_42.Thm_GlobalTheory_GKExtLevel_lev
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_cb.hex_59.Thm_GlobalTheory_MulSplit_IsG_equiv
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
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
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Affgl PositivityTheory.Rg.Rs GlobalTheory.BlockCap
open PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockDerivatives
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockSlices
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {r s : ℕ}
variable {U : Submodule ℂ (Sm E (r + s))} (hU : IsAutSt U) {c : ℂ} {T : Sm E (r + s) →ₗ[ℂ] Sm E (r + s)}
  (hT : IsSliceMap U c T)
include hU hT
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockSlices
theorem _root_.solution {ψ : Sm E (r + s)} (hψ : ψ ∈ U) (ℓ : Sm E r) (m₂ : GA E s)
    (h : ∀ m₁, ℓ.1 m₁ = (T ψ).1 (lev (Ad E) r s (m₁, m₂))) (o : Op E r) : act o ℓ ∈ LS U T := by
  cases o with
  | fin h' =>
    refine mem_LS_of (hU.1 (.fin (lev (Af E) r s (h', 1))) ψ hψ) _ m₂ fun m₁ => ?_
    have e : lev (Ad E) r s (finGL E r h', 1) = finGL E (r + s) (lev (Af E) r s (h', 1)) := by
      rw [← Slice1.lev_finGL, map_one]
    rw [act_fin_apply, h, hT.equiv _ _ hψ, act_fin_apply, Slice1.lev_mul_one, e]
  | cpt κ =>
    refine mem_LS_of (hU.1 (.cpt (Slice1.levK E r s κ)) ψ hψ) _ m₂ fun m₁ => ?_
    rw [act_cpt_apply, h, hT.equiv _ _ hψ, act_cpt_apply, Slice1.lev_mul_one, Slice1.infGL_levK]
  | lie X =>
    let n : Fin 2 → ℕ := ![r, s]
    have h2 : ∑ i, n i = n 0 + n 1 := CapFactor.two_sum n
    refine mem_LS_of (hU.1 (.lie (blockCLM (stdBlocks n h2) 0 X)) ψ hψ) _ m₂ fun m₁ => ?_
    have key := LinearMap.congr_fun
      (restrLin_lie (E := E) (stdBlocks n h2) (CapFactor.levPair (n := n) ((1 : GA E r), m₂)) 0 X) (T ψ)
    have hℓ : ℓ = restrLin (stdBlocks n h2) (CapFactor.levPair (n := n) ((1 : GA E r), m₂)) 0 (T ψ) :=
      Subtype.ext (funext fun y => by
        rw [h y]
        change _ = (T ψ).1 (leviEmb (Ad E) (stdBlocks n h2)
          (Function.update (CapFactor.levPair (n := n) ((1 : GA E r), m₂)) 0 y))
        rw [upd0, ← CapFactor.lev_eq_leviEmb]
        rfl)
    have key2 : (restrLin (stdBlocks n h2) (CapFactor.levPair (n := n) ((1 : GA E r), m₂)) 0
        (lie E (r + s) (blockCLM (stdBlocks n h2) 0 X) (T ψ))).1 m₁ = (lie E r X ℓ).1 m₁ := by
      rw [hℓ]
      exact congrArg (fun φ : Sm E (n 0) => φ.1 m₁) key
    rw [hT.equiv _ _ hψ]
    change (lie E r X ℓ).1 m₁ = (lie E (r + s) (blockCLM (stdBlocks n h2) 0 X) (T ψ)).1 (lev (Ad E) r s (m₁, m₂))
    rw [← key2]
    change (lie E (r + s) (blockCLM (stdBlocks n h2) 0 X) (T ψ)).1 (leviEmb (Ad E) (stdBlocks n h2)
      (Function.update (CapFactor.levPair (n := n) ((1 : GA E r), m₂)) 0 m₁)) = _
    rw [upd0, ← CapFactor.lev_eq_leviEmb]
    rfl
end PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockSlices
