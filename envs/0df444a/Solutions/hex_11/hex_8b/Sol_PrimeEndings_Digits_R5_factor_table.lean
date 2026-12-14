-- Prove2me | solution 1 for PrimeEndings.Digits.R5_factor_table
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T17:19:53.494973+00:00
-- url     : https://prove2.me/submissions/d3add8b9-507b-4538-8180-bcf068d54db5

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
# Digits and cofactors (R2–R6, R15–R17)

The arithmetic proofs are adapted from the supplied `prime-endings` development.
-/

namespace PrimeEndings.Digits

/-- R2's forward calculation: a unit modulo 10 has an allowed last digit. -/
lemma unit_digit {p : ℕ} (hp : Nat.Coprime p 10) :
    p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9 := by
  have h : Nat.gcd (p % 10) 10 = 1 := by
    rw [← Nat.gcd_rec]; exact (Nat.coprime_comm.mp hp)
  have hlt : p % 10 < 10 := Nat.mod_lt _ (by norm_num)
  interval_cases (p % 10) <;> simp_all



























end PrimeEndings.Digits


/-!
# Digits and cofactors (R2–R6, R15–R17)

The arithmetic proofs are adapted from the supplied `prime-endings` development.
-/






















open PrimeEndings.Digits


theorem solution (a b : ℕ) (h : Nat.Coprime (a * b) 10) :
    ((a * b) % 10 = 1 → (a % 10 = 1 ∧ b % 10 = 1) ∨ (a % 10 = 3 ∧ b % 10 = 7) ∨
        (a % 10 = 7 ∧ b % 10 = 3) ∨ (a % 10 = 9 ∧ b % 10 = 9)) ∧
    ((a * b) % 10 = 3 → (a % 10 = 1 ∧ b % 10 = 3) ∨ (a % 10 = 3 ∧ b % 10 = 1) ∨
        (a % 10 = 7 ∧ b % 10 = 9) ∨ (a % 10 = 9 ∧ b % 10 = 7)) ∧
    ((a * b) % 10 = 7 → (a % 10 = 1 ∧ b % 10 = 7) ∨ (a % 10 = 7 ∧ b % 10 = 1) ∨
        (a % 10 = 3 ∧ b % 10 = 9) ∨ (a % 10 = 9 ∧ b % 10 = 3)) ∧
    ((a * b) % 10 = 9 → (a % 10 = 1 ∧ b % 10 = 9) ∨ (a % 10 = 9 ∧ b % 10 = 1) ∨
        (a % 10 = 3 ∧ b % 10 = 3) ∨ (a % 10 = 7 ∧ b % 10 = 7)) := by
  rw [Nat.mul_mod]
  rcases unit_digit (Nat.Coprime.coprime_mul_right h) with ha | ha | ha | ha <;>
  rcases unit_digit (Nat.Coprime.coprime_mul_left h) with hb | hb | hb | hb <;>
  rw [ha, hb] <;> norm_num
