-- Prove2me | solution 1 for GlobalTheory.LeviEmbHC.col_cases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:36:50.758129+00:00
-- url     : https://prove2.me/submissions/cc84c95b-28da-415f-91da-872cad594df0

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatBoundTuple
import Definitions.hex_b1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementForm
import Definitions.hex_9d.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingHyperbolicSecond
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
open GlobalTheory GlobalTheory.LeviEmbHC
open Matrix GlobalTheory.DoubledPlaneEmb
variable {E : Type} [Field E] {n n₁ : ℕ}
namespace GlobalTheory.LeviEmbHC
theorem _root_.solution (j : Fin (1 + n₁ + 1)) :
    j = Fin.castAdd 1 (Fin.castAdd n₁ (0 : Fin 1)) ∨ (∃ l, j = mid l) ∨ j = Fin.natAdd (1 + n₁) (0 : Fin 1) := by
  induction j using Fin.addCases with
  | left a =>
    induction a using Fin.addCases with
    | left b => left; rw [Subsingleton.elim b 0]
    | right b => right; left; exact ⟨b, rfl⟩
  | right a => right; right; rw [Subsingleton.elim a 0]
end GlobalTheory.LeviEmbHC
