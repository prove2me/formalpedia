-- Prove2me | Definitions.hex_0d.hex_9e.Def_Paper_Defs_Defs
-- name    : Paper_Defs_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T15:41:03.497554+00:00
-- url     : https://prove2.me/theorems/0d9ed7d3-f1db-5da6-ac17-0838abe38d8d
-- title:
--   Paper
-- statement:
--   Definitions for Paper.Defs: Alive, CrossedOut, Survives, instDecidablePredNatSurvives, survives, instDecidableSurvives, candidateCount
-- source:
--   Attached universal-vanishing-3.zip, normalized from Paper.Defs; Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

import Mathlib
namespace LastDigitPaper
end LastDigitPaper
namespace PrimeEndings
end PrimeEndings
namespace UniversalVanishing
end UniversalVanishing
namespace ZeroCriteria
end ZeroCriteria
namespace analyticOrderAt
end analyticOrderAt
namespace prime_mod30
end prime_mod30
namespace primesSpec
end primesSpec
namespace LastDigitPaper.Contour
end LastDigitPaper.Contour
namespace LastDigitPaper.Moments
end LastDigitPaper.Moments
namespace LastDigitPaper.Series
end LastDigitPaper.Series
namespace LastDigitPaper.Zeta
end LastDigitPaper.Zeta
namespace PrimeEndings.Digits
end PrimeEndings.Digits
namespace PrimeEndings.Wheel30
end PrimeEndings.Wheel30
namespace PrimeEndings.ZetaBridge
end PrimeEndings.ZetaBridge
namespace UniversalVanishing.ContourBounds
end UniversalVanishing.ContourBounds
namespace UniversalVanishing.ExplicitFormula
end UniversalVanishing.ExplicitFormula
namespace UniversalVanishing.Normalization
end UniversalVanishing.Normalization
namespace UniversalVanishing.PrimeConnections
end UniversalVanishing.PrimeConnections
namespace ZeroCriteria.onCriticalLine_of_riemannHypothesis
end ZeroCriteria.onCriticalLine_of_riemannHypothesis
namespace LastDigitPaper.Contour.ClosedRectangle
end LastDigitPaper.Contour.ClosedRectangle
namespace LastDigitPaper.Contour.IsSievePrime
end LastDigitPaper.Contour.IsSievePrime
namespace LastDigitPaper.Contour.OpenRectangle
end LastDigitPaper.Contour.OpenRectangle
namespace LastDigitPaper.Contour.correctionPoint
end LastDigitPaper.Contour.correctionPoint
namespace LastDigitPaper.Contour.twoPiIInv
end LastDigitPaper.Contour.twoPiIInv
namespace LastDigitPaper.Moments.Admissibility
end LastDigitPaper.Moments.Admissibility
namespace LastDigitPaper.Moments.D40Continuation
end LastDigitPaper.Moments.D40Continuation
namespace LastDigitPaper.Moments.auxiliary
end LastDigitPaper.Moments.auxiliary
namespace LastDigitPaper.Moments.auxiliaryCorrectionIndices
end LastDigitPaper.Moments.auxiliaryCorrectionIndices
namespace LastDigitPaper.Moments.factor
end LastDigitPaper.Moments.factor
namespace LastDigitPaper.Moments.finiteD40
end LastDigitPaper.Moments.finiteD40
namespace LastDigitPaper.Moments.principalPoles
end LastDigitPaper.Moments.principalPoles
namespace LastDigitPaper.Moments.residuePoles
end LastDigitPaper.Moments.residuePoles
namespace LastDigitPaper.Series.copLambda
end LastDigitPaper.Series.copLambda
namespace LastDigitPaper.Series.residueD
end LastDigitPaper.Series.residueD
namespace LastDigitPaper.Series.zetaLocal
end LastDigitPaper.Series.zetaLocal
namespace PrimeEndings.Wheel30.survives
end PrimeEndings.Wheel30.survives
namespace UniversalVanishing.ExplicitFormula.normalizedPsi
end UniversalVanishing.ExplicitFormula.normalizedPsi
namespace UniversalVanishing.ExplicitFormula.zeroTerm
end UniversalVanishing.ExplicitFormula.zeroTerm
namespace UniversalVanishing.PrimeConnections.coprimePsi
end UniversalVanishing.PrimeConnections.coprimePsi
namespace UniversalVanishing.PrimeConnections.psiSelect
end UniversalVanishing.PrimeConnections.psiSelect
namespace UniversalVanishing.PrimeConnections.residuePsi
end UniversalVanishing.PrimeConnections.residuePsi
namespace UniversalVanishing.PrimeConnections.truncatedD10
end UniversalVanishing.PrimeConnections.truncatedD10
namespace UniversalVanishing.PrimeConnections.truncatedResidueD
end UniversalVanishing.PrimeConnections.truncatedResidueD
namespace LastDigitPaper.Moments.Admissibility.correctionIndexSet
end LastDigitPaper.Moments.Admissibility.correctionIndexSet
namespace LastDigitPaper.Moments.Admissibility.correctionIndices
end LastDigitPaper.Moments.Admissibility.correctionIndices

/-!
# Definitions used in the last-digit paper

The three sieve predicates are adapted, with attribution, from the `prime-endings`
formal development cited by the PDF. They are kept definitionally identical to
that development, apart from the documentation invariant that is added here.
-/

namespace PrimeEndings

/-- R1 (Definition 1.1, p. 2): screened survival on the 40%. -/
def Survives (n : ℕ) : Prop :=
  5 < n ∧ (n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) ∧
    ∀ p < n + 1, p * p ≤ n → p ∣ n → ¬ p.Prime

instance (n : ℕ) : Decidable (Survives n) := by unfold Survives; infer_instance

/-- R14 (Equation 1, p. 6): removal in the window `[a,b]`. -/
def CrossedOut (a b n : ℕ) : Prop :=
  ∃ p k, p.Prime ∧ 3 ≤ p ∧ p ≠ 5 ∧ p * p ≤ b ∧ Nat.Coprime k 10 ∧
    max p ((a + p - 1) / p) ≤ k ∧ k ≤ b / p ∧ p * k = n

/-- R22 (Definition 5.4, p. 8): remaining alive after primes through `P`. -/
def Alive (P n : ℕ) : Prop :=
  5 < n ∧ Nat.Coprime n 10 ∧
    ∀ q k, q.Prime → 3 ≤ q → q ≠ 5 → q ≤ P → Nat.Coprime k 10 → q ≤ k → q * k ≠ n







end PrimeEndings

namespace PrimeEndings.Wheel30

/-- R30 (Definition 6.1, p. 9): the mod-30 survivor predicate. -/
def survives (n : ℕ) : Prop :=
  (n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) ∧ n % 3 ≠ 0

instance : DecidablePred survives := fun n ↦ by unfold survives; infer_instance

end PrimeEndings.Wheel30



/-- The closed-form count of candidates above 5 and below `y`. -/
def candidateCount (y : ℕ) : ℕ :=
  4 * (y / 10) + ([1, 3, 7, 9].filter fun d => decide (d ≤ y % 10)).length - 2


