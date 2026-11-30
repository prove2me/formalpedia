-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HwConjInf.inV_trivAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:33:36.268422+00:00
-- url     : https://prove2.me/submissions/b1c0643b-871a-405f-bbe6-161789b93c78

import Definitions.hex_4c.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_ConjugationSwap
import Definitions.hex_f9.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_VmulCommEvPt
import Theorems.hex_f4.hex_36.Thm_PI_UnitaryGroupMassFormula_HwConjInf_conj_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP Matrix
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
namespace PI.UnitaryGroupMassFormula.HwConjInf
theorem _root_.solution (τ : L →+* ℂ) (y : Vars L n → ℂ) (hy : InV y) : InV (trivAt τ y) := by
  intro σ
  by_cases h : σ = τ ∨ σ = ComplexEmbedding.conjugate τ
  · have h' : ComplexEmbedding.conjugate σ = τ ∨ ComplexEmbedding.conjugate σ = ComplexEmbedding.conjugate τ := by
      rcases h with h | h <;> subst h <;> simp [conj_conj]
    refine ⟨1, fun i j => ⟨?_, ?_⟩⟩
    · simp only [trivAt, if_pos h]; simp [Matrix.one_apply]
    · simp only [trivAt, if_pos h']; simp [Matrix.one_apply, eq_comm]
  · have h' : ¬ (ComplexEmbedding.conjugate σ = τ ∨ ComplexEmbedding.conjugate σ = ComplexEmbedding.conjugate τ) := by
      rintro (h1 | h1)
      · exact h (Or.inr (by rw [← h1, conj_conj]))
      · exact h (Or.inl (by rw [← conj_conj σ, h1, conj_conj]))
    obtain ⟨B, hB⟩ := hy σ
    exact ⟨B, fun i j => by simp only [trivAt, h, h', if_false]; exact hB i j⟩
end PI.UnitaryGroupMassFormula.HwConjInf
