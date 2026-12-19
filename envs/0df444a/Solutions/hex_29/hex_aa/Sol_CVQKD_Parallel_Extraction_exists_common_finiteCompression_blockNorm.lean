-- Prove2me | solution 1 for CVQKD.Parallel.Extraction.exists_common_finiteCompression_blockNorm
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:47.226399+00:00
-- url     : https://prove2.me/submissions/85319d60-61d6-4e51-b1b2-9570108a7692

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Theorems.hex_e5.hex_40.Thm_CVQKD_Parallel_Extraction_exists_common_finiteCompression

noncomputable section

/-! Common finite compressions in the genuine trace norm. Limits are taken
at already-existing operators; no completeness of HermitianTC is assumed. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Extraction
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap InnerProductSpace
variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Fintype J]

theorem solution (T : J → HermitianTC E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (U : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] E),
      blockNorm (fun j => T j - sandwichMap U.toContinuousLinearMap
        (sandwichMap U.toContinuousLinearMap.adjoint (T j))) < ε := by
  let δ := ε / ((Fintype.card J : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨m, U, hU⟩ := exists_common_finiteCompression T hδ
  refine ⟨m, U, ?_⟩
  calc
    _ ≤ (Fintype.card J : ℝ) * δ := by
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => (hU j).le)
      simpa only [blockNorm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hs
    _ < ε := by
      dsimp [δ]
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ (by positivity : 0 < (Fintype.card J : ℝ) + 1)).mpr
      nlinarith
