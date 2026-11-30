-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HwConjInf.inV_evPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:23:05.045057+00:00
-- url     : https://prove2.me/submissions/60bfed6f-c2b1-46f3-b340-49a220cc9dbd

import Definitions.hex_4c.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_ConjugationSwap
import Definitions.hex_f9.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_VmulCommEvPt
import Theorems.hex_f4.hex_36.Thm_PI_UnitaryGroupMassFormula_HwConjInf_conj_conj
import Theorems.hex_0f.hex_af.Thm_PI_UnitaryGroupMassFormula_HwConjInf_conj_ne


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
theorem _root_.solution (τ : L →+* ℂ) (g : GL (Fin n) ℂ) : InV (evPt τ g) := by
  intro σ
  by_cases h1 : σ = τ
  · subst h1
    refine ⟨g, fun i j => ⟨?_, ?_⟩⟩
    · simp [evPt]
    · simp [evPt, conj_ne σ]
  · by_cases h2 : σ = ComplexEmbedding.conjugate τ
    · subst h2
      refine ⟨tInv g, fun i j => ⟨?_, ?_⟩⟩
      · simp [evPt, conj_ne τ, tInv]
      · simp [evPt, conj_conj, tInv]
    · have h3 : ComplexEmbedding.conjugate σ ≠ τ := fun h => h2 (by rw [← h, conj_conj])
      have h4 : ComplexEmbedding.conjugate σ ≠ ComplexEmbedding.conjugate τ := fun h => h1 (by
        rw [← conj_conj σ, h, conj_conj])
      refine ⟨1, fun i j => ⟨?_, ?_⟩⟩
      · simp [evPt, h1, h2, Matrix.one_apply]
      · simp [evPt, h3, h4, Matrix.one_apply, eq_comm]
end PI.UnitaryGroupMassFormula.HwConjInf
