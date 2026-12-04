-- Prove2me | solution 1 for GlobalTheory.BlockDiagonalOmegaIdentities.boxFn_mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:29:49.620878+00:00
-- url     : https://prove2.me/submissions/a755533d-4443-4147-96c6-6c2e57ecf91a

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_a9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatBoxDecomposition
import Definitions.hex_be.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenStabilizerSchwartzBruhat
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrix
import Definitions.hex_1f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusReciprocityUnitary
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_BlockDiagonalOmegaIdentities_mul_mem_box
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WeilM GlobalTheory.SplitFlip GlobalTheory.RankCoinv MeasureTheory ValuativeRel
open scoped Matrix
open GlobalTheory GlobalTheory.BlockDiagonalOmegaIdentities
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.BlockDiagonalOmegaIdentities
theorem _root_.solution {a d : ℕ} (ϖ : kˣ) (m : ℕ) (C Y : Matrix (Fin a) (Fin d) k) {M : GL (Fin d) k}
    (hM : M ∈ GlobalTheory.SplitWeil.KO k (Fin d)) :
    boxFn ϖ C (fun _ => m) (Y * (M⁻¹).val) = boxFn ϖ (C * M.val) (fun _ => m) Y := by
  obtain ⟨h1, h2⟩ := (mem_KO_iff M).1 hM
  by_cases hY : Y ∈ box ϖ (C * M.val) (fun _ => m)
  · have := mul_mem_box ϖ m h2 hY
    rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at this
    rw [boxFn, boxFn, Set.indicator_of_mem hY, Set.indicator_of_mem this]; rfl
  · have : Y * (M⁻¹).val ∉ box ϖ C (fun _ => m) := fun h => hY (by
      have := mul_mem_box ϖ m h1 h
      rwa [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one] at this)
    rw [boxFn, boxFn, Set.indicator_of_notMem hY, Set.indicator_of_notMem this]
end GlobalTheory.BlockDiagonalOmegaIdentities
