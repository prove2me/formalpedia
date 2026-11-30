-- Prove2me | solution 1 for BookProof.ChapterSirkGramWhitening.exists_whitened_isometry_onto_span
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-09-12T23:30:01.545984+00:00
-- url     : https://prove2.me/submissions/79975a41-743c-42fd-9c19-a690161e4b52

-- Generated from ChapterSirkGramWhitening.lean — solution of BookProof.ChapterSirkGramWhitening.exists_whitened_isometry_onto_span
import Mathlib
import Definitions.hex_ab.hex_77.Def_ChapterSirkGramWhitening
import Theorems.hex_aa.hex_43.Thm_BookProof_ChapterSirkGramWhitening_whitened_adjoint_comp_self
import Theorems.hex_58.hex_4a.Thm_BookProof_ChapterSirkGramWhitening_range_whitened
import Theorems.hex_b0.hex_3b.Thm_BookProof_ChapterSirkGramWhitening_exists_isWhitening
open BookProof.ChapterSirkGramWhitening









noncomputable section


open scoped InnerProductSpace
open Matrix
open BookProof.ChapterH4 BookProof.ChapterSirkWhitening

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

set_option maxHeartbeats 1000000 in
theorem solution {m : ℕ} {w : Fin m → E}
    (hw : LinearIndependent ℂ w) :
    ∃ T : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m),
      IsWhitening w T ∧
      (ContinuousLinearMap.adjoint (whitened w T)).comp (whitened w T)
        = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m)) ∧
      LinearMap.range (whitened w T : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] E)
        = Submodule.span ℂ (Set.range w) := by

  obtain ⟨T, hbij, hT⟩ := exists_isWhitening hw
  exact ⟨T, hT, whitened_adjoint_comp_self w hT, range_whitened w hbij.2⟩
