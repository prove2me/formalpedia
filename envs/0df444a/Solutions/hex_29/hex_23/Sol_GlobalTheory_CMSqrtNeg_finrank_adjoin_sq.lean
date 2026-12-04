-- Prove2me | solution 1 for GlobalTheory.CMSqrtNeg.finrank_adjoin_sq
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-04T21:19:18.503782+00:00
-- url     : https://prove2.me/submissions/e9b0a569-428b-4c4f-af70-ce445d659885

import Mathlib
import Definitions.hex_40.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_Imports
import Definitions.hex_97.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraMapMemMaximalRealSubfieldIff
import Definitions.hex_74.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSqrtTotallyNegative
import Definitions.hex_b3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCmQuadraticAdjoinSqrtNegNat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped IntermediateField
open GlobalTheory GlobalTheory.CMSqrtNeg
theorem solution {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] (c : E) (t : Ω)
    (ht : t ^ 2 = algebraMap E Ω c) (hn : t ∉ Set.range (algebraMap E Ω)) :
    IsIntegral E t ∧ Module.finrank E E⟮t⟯ = 2 := by
  have hp : (Polynomial.X ^ 2 - Polynomial.C c : Polynomial E).Monic := by
    exact Polynomial.monic_X_pow_sub_C c (by norm_num)
  have hroot : Polynomial.aeval t (Polynomial.X ^ 2 - Polynomial.C c : Polynomial E) = 0 := by
    simp [ht]
  have hint : IsIntegral E t := ⟨_, hp, by rwa [Polynomial.aeval_def] at hroot⟩
  refine ⟨hint, ?_⟩
  rw [IntermediateField.adjoin.finrank hint]
  have hdvd : minpoly E t ∣ (Polynomial.X ^ 2 - Polynomial.C c : Polynomial E) := minpoly.dvd E t hroot
  have hdeg2 : (Polynomial.X ^ 2 - Polynomial.C c : Polynomial E).natDegree = 2 := by
    rw [Polynomial.natDegree_X_pow_sub_C]
  have hle : (minpoly E t).natDegree ≤ 2 := by
    rw [← hdeg2]; exact Polynomial.natDegree_le_of_dvd hdvd (hp.ne_zero)
  have hne1 : (minpoly E t).natDegree ≠ 1 := by
    intro h1
    apply hn
    have := minpoly.natDegree_eq_one_iff.mp h1
    exact this
  have hpos : 0 < (minpoly E t).natDegree := minpoly.natDegree_pos hint
  omega
