-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LR.der_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:42:19.754952+00:00
-- url     : https://prove2.me/submissions/736513ec-8503-4ce0-9520-21c27cb6e699

import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_0f.hex_60.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQHW
import Definitions.hex_36.hex_35.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQWordAdj
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_dd.hex_b5.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RowGenDerivative
import Theorems.hex_ae.hex_f4.Thm_Formalism_CohomologicalDescent_LR_der_X
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility
namespace Formalism.CohomologicalDescent.LR
theorem _root_.solution {r n : ℕ} (a b c d : Fin r) (f : MvPolynomial (Fin r × Fin n) ℚ) :
    der r n a b (der r n c d f) - der r n c d (der r n a b f) =
      (if b = c then der r n a d f else 0) - (if d = a then der r n c b f else 0) := by
  have h : ⁅der r n a b, der r n c d⁆ =
      (if b = c then der r n a d else 0) - (if d = a then der r n c b else 0) := by
    apply MvPolynomial.derivation_ext
    rintro ⟨x, s⟩
    rw [Derivation.commutator_apply, Derivation.sub_apply]
    have e3 : ∀ (P : Prop) [Decidable P]
        (D : Derivation ℚ (MvPolynomial (Fin r × Fin n) ℚ) (MvPolynomial (Fin r × Fin n) ℚ))
        (g : MvPolynomial (Fin r × Fin n) ℚ), (if P then D else 0) g = if P then D g else 0 := by
      intro P _ D g
      split_ifs <;> simp
    simp only [e3, der_X]
    by_cases h1 : x = d
    · subst h1
      by_cases h2 : x = b
      · subst h2
        by_cases h3 : x = c
        · subst h3
          by_cases h4 : x = a
          · subst h4; simp [der_X]
          · have h4' : ¬ a = x := fun h => h4 h.symm
            simp [der_X, h4, h4']
        · have h3' : ¬ c = x := fun h => h3 h.symm
          by_cases h4 : x = a
          · subst h4; simp [der_X, h3, h3']
          · have h4' : ¬ a = x := fun h => h4 h.symm
            simp [der_X, h3, h4, h3', h4']
      · by_cases h3 : b = c
        · subst h3; simp [der_X, h2]
        · have h3' : ¬ c = b := fun h => h3 h.symm
          simp [der_X, h2, h3, h3']
    · by_cases h2 : x = b
      · subst h2
        by_cases h4 : d = a
        · subst h4; simp [der_X, h1]
        · have h4' : ¬ a = d := fun h => h4 h.symm
          simp [der_X, h1, h4, h4']
      · simp [der_X, h1, h2]
  have h' := congrArg (fun D => D f) h
  simp only [Derivation.commutator_apply, Derivation.sub_apply] at h'
  rw [h']
  split_ifs <;> simp
end Formalism.CohomologicalDescent.LR
