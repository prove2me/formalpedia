-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HwConjInf.conj_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T18:43:40.487453+00:00
-- url     : https://prove2.me/submissions/081cb1f8-1fc3-454b-b638-eb3dec4989ee

import Definitions.hex_a2.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GlueStep
import Definitions.hex_29.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_LongestElementTranspose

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
theorem _root_.solution (τ : L →+* ℂ) : ComplexEmbedding.conjugate τ ≠ τ := by
  have h : ¬ ComplexEmbedding.IsReal τ := by
    rw [← InfinitePlace.isComplex_mk_iff]; exact IsTotallyComplex.isComplex _
  rwa [ComplexEmbedding.isReal_iff] at h
end PI.UnitaryGroupMassFormula.HwConjInf
