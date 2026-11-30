-- Prove2me | solution 1 for GlobalTheory.T.aeval_eq_zero_low_coeff_three_nilpotents
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:39:25.668968+00:00
-- url     : https://prove2.me/submissions/0bee7a06-546c-44a5-a1ac-f2a34420f3dc

import Mathlib
import Definitions.hex_aa.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalEqZeroLowCoeffThreeNilpotents
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalEqZeroLowCoeffThreeNilpotentsStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a6.hex_40.Thm_GlobalTheory_NewPrime_aeval_eq_zero_of_low_coeff_of_three_nilpotent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet GlobalTheory.NewPrime GlobalTheory.Published.PoitouTate
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O B : Type) [CommRing O] [CommRing B] [Algebra O B] (ι : Type) (t x y : B) (K m : ℕ) (ξ : ι → B) (F : MvPolynomial ι O), t ^ K = 0 → x * x = 0 → y ^ m = 0 → (∀ q, t ∣ ξ q ∨ ξ q = x ∨ ξ q = y) → (∀ u : ι →₀ ℕ, u.degree < K + m → algebraMap O B (F.coeff u) = 0) → MvPolynomial.aeval ξ F = 0 := by
  first | exact @GlobalTheory.NewPrime.aeval_eq_zero_of_low_coeff_of_three_nilpotent | exact GlobalTheory.NewPrime.aeval_eq_zero_of_low_coeff_of_three_nilpotent | (intros; apply GlobalTheory.NewPrime.aeval_eq_zero_of_low_coeff_of_three_nilpotent <;> assumption)
end _root_.GlobalTheory.T
