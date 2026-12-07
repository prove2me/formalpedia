-- Prove2me | solution 1 for GlobalTheory.NormalCore.exists_pos_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:17:48.050685+00:00
-- url     : https://prove2.me/submissions/27bc2a04-feb2-4e9d-a3d5-018038afdae1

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
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_45.hex_6d.Thm_GlobalTheory_LeviIso_IsFrame_sum_mul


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
theorem _root_.solution {ι : Type} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℂ) (c : ℂ)
    (hf : ∀ i ∈ s, ∃ r : ℝ, 0 < r ∧ f i = r * c) : ∃ P : ℝ, 0 < P ∧ ∑ i ∈ s, f i = P * c := by
  choose! r hr using hf
  refine ⟨∑ i ∈ s, r i, Finset.sum_pos (fun i hi => (hr i hi).1) hs, ?_⟩
  rw [Finset.sum_congr rfl fun i hi => (hr i hi).2, Complex.ofReal_sum, Finset.sum_mul]
end GlobalTheory.NormalCore
