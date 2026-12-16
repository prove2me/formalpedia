-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LimV.NodeCarry.carries_nodeFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:27:50.50383+00:00
-- url     : https://prove2.me/submissions/0368fe38-ae59-4267-86c2-d60375a93c50

import Mathlib
import Definitions.hex_b4.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NodeFunctionLeviDecompositionStatement
import Definitions.hex_29.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatNodeFunctionStatement
import Definitions.hex_7c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStable
import Definitions.hex_b6.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CarriesInducedNode
import Theorems.hex_52.hex_43.Thm_GlobalTheory_CompanionTheory_LimV_NodeCarry_mul_mem_Sm
import Theorems.hex_75.hex_2b.Thm_GlobalTheory_CompanionTheory_LimV_NodeCarry_memInd2_of_mem
import Theorems.hex_f8.hex_01.Thm_GlobalTheory_CompanionTheory_LimV_NodeCarry_carries_translate
import Theorems.hex_48.hex_e0.Thm_GlobalTheory_CompanionTheory_LimV_NodeCarry_nodeFn_slice
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_13.hex_42.Thm_GlobalTheory_GKExtLevel_lev
import Theorems.hex_fb.hex_ef.Thm_GlobalTheory_RealWeil_Good_sm
import Theorems.hex_59.hex_f5.Thm_GlobalTheory_T_flat_node_function
import Theorems.hex_20.hex_74.Thm_GlobalTheory_T_node_function_levi_decomposition
import Theorems.hex_d2.hex_0a.Thm_P2M_PositivityTheory_Rg_Rs_InducedTensorMap_D_unip_add__2fb7f7fd06a1
import Theorems.hex_39.hex_cc.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_A_sum_mem
import Theorems.hex_2b.hex_54.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_tensor_pair_finite_sum
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.CompanionTheory.LimV
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LimV GlobalTheory.CompanionTheory.LimV.NodeCarry
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N r s : ℕ}
namespace GlobalTheory.CompanionTheory.LimV.NodeCarry
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ} (e₁ : GA E r → ℂ) (e₂ : GA E s → ℂ) (U₁ U₁' : Submodule ℂ (Sm E r)) (U₂ U₂' : Submodule ℂ (Sm E s)), FlatFn e₁ → FlatFn e₂ → FinStable U₁ → FinStable U₁' → FinStable U₂ → FinStable U₂' → Carries e₁ U₁ U₁' → Carries e₂ U₂ U₂' → Carries (nodeFn e₁ e₂) (indSpan U₁ U₂) (indSpan U₁' U₂') := by
  intro E _ _ _ r s e₁ e₂ U₁ U₁' U₂ U₂' h₁ h₂ s₁ s₁' s₂ s₂' c₁ c₂ φ hφ
  have hF := GlobalTheory.T.flat_node_function e₁ e₂ h₁ h₂
  have hI := memInd2_of_mem hφ
  refine ⟨⟨fun x => nodeFn e₁ e₂ x * φ.1 x, mul_mem_Sm hF.sm φ.2⟩,
    Submodule.subset_span ⟨fun u g => ?_, fun k g => ?_⟩, fun _ => rfl⟩
  · change nodeFn e₁ e₂ (unip u * g) * φ.1 (unip u * g) = nodeFn e₁ e₂ g * φ.1 g
    rw [hI.1]
    obtain ⟨v, m, k, c, hc, rfl⟩ := exists_iw g
    rw [← mul_assoc, ← mul_assoc, ← D.unip_add', GlobalTheory.T.node_function_levi_decomposition e₁ e₂ h₁ h₂ _ _ _ _ hc,
      GlobalTheory.T.node_function_levi_decomposition e₁ e₂ h₁ h₂ _ _ _ _ hc]
  · obtain ⟨p, hp⟩ := nodeFn_slice h₁ h₂ k g
    obtain ⟨n, ψ₁, ψ₂, u₁, u₂, hs⟩ := tensor_pair_finite_sum (hI.2 k g)
    choose a ha hae using fun i => carries_translate s₁ s₁' c₁ p.1 (u₁ i)
    choose b hb hbe using fun i => carries_translate s₂ s₂' c₂ p.2 (u₂ i)
    convert A.sum_mem ha hb using 1
    funext m
    have hm : φ.1 (lev (Ad E) r s m * cf (r + s) k g) = ∑ i, (ψ₁ i).1 m.1 * (ψ₂ i).1 m.2 := congrFun hs m
    change nodeFn e₁ e₂ (lev (Ad E) r s m * cf (r + s) k g) * φ.1 (lev (Ad E) r s m * cf (r + s) k g) = _
    rw [hm, hp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hae, hbe]
    ring
end GlobalTheory.CompanionTheory.LimV.NodeCarry
