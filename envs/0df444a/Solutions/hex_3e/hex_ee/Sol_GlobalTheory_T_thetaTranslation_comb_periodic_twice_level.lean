-- Prove2me | solution 1 for GlobalTheory.T.thetaTranslation_comb_periodic_twice_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:06:57.23005+00:00
-- url     : https://prove2.me/submissions/f8472b36-841d-4052-b6f9-9e5a42acab3b

import Mathlib
import Definitions.hex_ea.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationCombPeriodicTwiceLevel
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_44.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableComb
import Definitions.hex_d2.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationCombPeriodicTwiceLevelStatement
import Theorems.hex_97.hex_0b.Thm_GlobalTheory_GalTheta_Period_period


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.GalTheta
open scoped BigOperators
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (T : Tor D) (N N' : ℕ) (A : AddSubgroup (VC D N N')), (∀ x ∈ A, ∀ y ∈ A, ∃ m : ℤ, (Hf D T x y).im = m) → (∀ x ∈ A, ∃ m : ℤ, qH D T x = m) → ∀ (k : ℕ) (c : Fin k → ℂ) (t : Fin k → VC D N N') (e₀ : VC D N N' → ℂ) (x : VC D N N') (m₀ : ℕ), e₀ ∈ ThSp D T A → m₀ • x ∈ A → (∀ i, m₀ • t i ∈ A) → ∀ l ∈ A, U D T (x + (2 * m₀) • l) (comb D T c t e₀) = U D T x (comb D T c t e₀) ∧ wdPh D T (x + (2 * m₀) • l) = wdPh D T x := by
  first | exact @GlobalTheory.GalTheta.Period.period | exact GlobalTheory.GalTheta.Period.period | (intros; apply GlobalTheory.GalTheta.Period.period <;> assumption)
end _root_.GlobalTheory.T
