-- Prove2me | solution 1 for PvsNP.padded_qbf_clause_literal_selector
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T20:21:45.994483+00:00
-- url     : https://prove2.me/submissions/cf60b45f-4ce0-4f3a-968f-ddb00895fdbc

import Mathlib

namespace PvsNP.QbfSelectorBookkeeping

/-- Quantifying over padded clause codes preserves the CNF truth value. Invalid clauses are vacuous, while missing literals are false. -/
theorem padded_clause_literal_selector {clauseCount clauseCodes literalCodes : ℕ}
    (enoughClauseCodes : clauseCount ≤ clauseCodes) (hasLiteralCode : 0 < literalCodes)
    (entry : Fin clauseCount → Fin literalCodes → Option Bool) :
    (∀ clause : Fin clauseCodes, ∃ literal : Fin literalCodes,
       (if valid : clause.val < clauseCount then
          (entry ⟨clause.val, valid⟩ literal).getD false
        else true) = true) ↔
      (∀ clause : Fin clauseCount, ∃ literal : Fin literalCodes,
        entry clause literal = some true) := by
  classical
  constructor
  · intro h clause
    obtain ⟨literal, hl⟩ := h ⟨clause.val, lt_of_lt_of_le clause.isLt enoughClauseCodes⟩
    refine ⟨literal, ?_⟩
    simp only [dif_pos clause.isLt] at hl
    cases result : entry clause literal with
    | none => simp [result] at hl
    | some bit =>
        simp [result] at hl
        simp [hl]
  · intro h clause
    by_cases valid : clause.val < clauseCount
    · obtain ⟨literal, hl⟩ := h ⟨clause.val, valid⟩
      exact ⟨literal, by simp [valid, hl]⟩
    · exact ⟨⟨0, hasLiteralCode⟩, by simp [valid]⟩

end PvsNP.QbfSelectorBookkeeping

theorem solution {clauseCount clauseCodes literalCodes : ℕ}
    (enoughClauseCodes : clauseCount ≤ clauseCodes) (hasLiteralCode : 0 < literalCodes)
    (entry : Fin clauseCount → Fin literalCodes → Option Bool) :
    (∀ clause : Fin clauseCodes, ∃ literal : Fin literalCodes,
       (if valid : clause.val < clauseCount then
          (entry ⟨clause.val, valid⟩ literal).getD false
        else true) = true) ↔
      (∀ clause : Fin clauseCount, ∃ literal : Fin literalCodes,
        entry clause literal = some true) := by
  exact PvsNP.QbfSelectorBookkeeping.padded_clause_literal_selector
    enoughClauseCodes hasLiteralCode entry
