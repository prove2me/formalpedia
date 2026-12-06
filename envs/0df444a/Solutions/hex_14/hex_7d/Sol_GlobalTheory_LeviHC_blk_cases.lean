-- Prove2me | solution 1 for GlobalTheory.LeviHC.blk_cases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:38:24.115224+00:00
-- url     : https://prove2.me/submissions/2a899980-d9f2-4bac-baf2-d5f4ba3736e1

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_d5.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingHyperbolicThird
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
noncomputable section
open GlobalTheory GlobalTheory.LeviHC
open Matrix
namespace GlobalTheory.LeviHC
theorem _root_.solution {n₁ : ℕ} (i : Fin (1 + n₁ + 1)) :
    (∃ a, i = Fin.castAdd 1 (Fin.castAdd n₁ a)) ∨ (∃ k, i = mid k) ∨ (∃ a, i = Fin.natAdd (1 + n₁) a) := by
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left a => exact Or.inl ⟨a, rfl⟩
    | right k => exact Or.inr (Or.inl ⟨k, rfl⟩)
  | right a => exact Or.inr (Or.inr ⟨a, rfl⟩)
end GlobalTheory.LeviHC
