-- Prove2me | solution 1 for GlobalTheory.NormalCore.cells_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:20:18.822172+00:00
-- url     : https://prove2.me/submissions/65b04365-5c10-4a0f-8f86-2abe1bcad8d2

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemTwistSpan
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_43.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankBilinearInvariantScalingStatement
import Definitions.hex_ba.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalValueFirstClopenPartitionStatement
import Definitions.hex_32.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalValueSecondClopenPartitionStatement
import Definitions.hex_e1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RefinedBoxDisjointCoverStatement
import Definitions.hex_da.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EboxIsClopenStatement
import Definitions.hex_f1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalUniformizerBoxTransformStatement
import Definitions.hex_31.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalUnitBoxInvariantStatement
import Definitions.hex_a0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialCharacterUniformizerOrUnitStatement
import Definitions.hex_f4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentBoxMovedByGlStatement
import Definitions.hex_f8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRowSectionExistsStatement
import Definitions.hex_5f.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRightInverseExistsStatement
import Definitions.hex_53.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralGlBoxTransformStatement
import Definitions.hex_e9.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantBilinearNontrivialCharacter
import Theorems.hex_4c.hex_9f.Thm_GlobalTheory_NormalCore_self_mem_ebox
import Theorems.hex_36.hex_ae.Thm_GlobalTheory_NormalCore_exists_pos_sum
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_7f.hex_86.Thm_GlobalTheory_T_ebox_isClopen
import Theorems.hex_d4.hex_65.Thm_GlobalTheory_T_principal_value_second_clopen_partition
import Theorems.hex_9d.hex_1c.Thm_GlobalTheory_T_refined_box_disjoint_cover
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormalCore
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.NormalCore
theorem _root_.solution {n d : ℕ} {ϖ : kˣ} (hϖ : IsUnif ϖ) (Bf : fullRk k n d →ₗ[ℂ] fullRk k n d →ₗ⋆[ℂ] ℂ)
    (p : Matrix (Fin n) (Fin d) k) (r r' : Fin n → Fin d → ℕ) (hr : ∀ i j, r i j ≤ r' i j)
    (B₁ : Set (Matrix (Fin n) (Fin d) k)) (c : ℂ)
    (hm : (ebox ϖ p r).indicator (1 : Matrix (Fin n) (Fin d) k → ℂ) ∈ fullRk k n d)
    (hc : ∀ x ∈ ebox ϖ p r, ∃ t : ℝ, 0 < t ∧ pv Bf B₁ (ebox ϖ x r') = t * c) :
    ∃ P : ℝ, 0 < P ∧ pv Bf B₁ (ebox ϖ p r) = P * c := by
  obtain ⟨S, hS⟩ := GlobalTheory.T.refined_box_disjoint_cover k (Fin n) (Fin d) ϖ hϖ r r' hr
  obtain ⟨hU, hD⟩ := hS p
  rw [GlobalTheory.T.principal_value_second_clopen_partition k n d Bf _ S (fun x => ebox ϖ (p + x) r') B₁ _ hm (fun x _ => GlobalTheory.T.ebox_isClopen k _ _ ϖ _ _) hD hU]
  refine exists_pos_sum S ?_ _ c fun x hx => hc _ ?_
  · have := self_mem_ebox ϖ p r
    rw [hU] at this
    obtain ⟨x, hx, -⟩ := Set.mem_iUnion₂.1 this
    exact ⟨x, hx⟩
  · rw [hU]
    exact Set.mem_iUnion₂.2 ⟨x, hx, self_mem_ebox _ _ _⟩
end GlobalTheory.NormalCore
