-- Prove2me | solution 2 for BookProof.ChapterStatementOperator.ModelStatement.truthValue_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:49:03.833237+00:00
-- url     : https://prove2.me/submissions/bcdc562d-c82f-423c-9916-196e551ba347

-- Generated from ChapterStatementOperator.lean — theorem BookProof.ChapterStatementOperator.ModelStatement.truthValue_eq_zero_iff
import Mathlib
import Definitions.hex_df.hex_e2.Def_ChapterStatementOperator
open BookProof.ChapterStatementOperator
open BookProof.ChapterStatementOperator



open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (S : ModelStatement H) (ψ : H)
theorem solution : S.truthValue ψ = 0 ↔ S.op ψ = 0 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold S.truthValue; try unfold S.op; first | tauto | simp_all | grind | aesop)
