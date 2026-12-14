-- Prove2me | Definitions.hex_4c.hex_8d.Def_Paper_Series_Defs
-- name    : Paper_Series_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T15:41:16.015483+00:00
-- url     : https://prove2.me/theorems/4c8d195a-fe22-5106-b9eb-7d68db080aae
-- title:
--   Paper Series
-- statement:
--   Definitions for Paper.Series: D10, D40, DAll, R45_statement, R46_statement, baseD, copLambda, residueD, zetaLocal
-- source:
--   Attached universal-vanishing-3.zip, normalized from Paper.Series; Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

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
# Sieve generating functions (R45 onward)

This module keeps the displayed base-prime series separate from the corrected
residue-class von Mangoldt series.
-/

open Complex DirichletCharacter ArithmeticFunction

namespace LastDigitPaper.Series

/-- The indicator of coprimality to 10 multiplied by the von Mangoldt function. -/
noncomputable def copLambda (n : ℕ) : ℂ := if n.Coprime 10 then (Λ n : ℂ) else 0

/-- The displayed aggregate generating function of the accepted primes. -/
noncomputable def D10 (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, if (p : ℕ) = 2 ∨ (p : ℕ) = 5 then 0
    else (Real.log (p : ℕ) : ℂ) / ((p : ℂ) ^ s - 1)

/-- The displayed, base-prime-filtered ending series. Its condition is on `p % 10`,
not on the prime-power index. -/
noncomputable def baseD (u : ℕ) (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, if 5 < (p : ℕ) ∧ (p : ℕ) % 10 = u % 10
    then (Real.log (p : ℕ) : ℂ) / ((p : ℂ) ^ s - 1) else 0

/-- The corrected residue-class von Mangoldt series, which is the one to which
character projection applies. -/
noncomputable def residueD (u : ℕ) (s : ℂ) : ℂ :=
  LSeries (fun n => if n % 10 = u % 10 then (Λ n : ℂ) else 0) s













/-- One term for the full zeta sum, with no part of the accepted sieve removed. -/
noncomputable def zetaLocal (p : Nat.Primes) (s : ℂ) : ℂ :=
  (Real.log (p : ℕ) : ℂ) / ((p : ℂ) ^ s - 1)

/-- The full prime sum before removing the two local factors. -/
noncomputable def DAll (s : ℂ) : ℂ := ∑' p : Nat.Primes, zetaLocal p s





















/-- The paper's actual displayed sum (8.1), over prime bases strictly greater than 5.
This differs from `D10`: it also omits every power of 3. -/
noncomputable def D40 (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, if 5 < (p : ℕ) then zetaLocal p s else 0









/-- The source's displayed assertion (8.1), including its full convergence quantifier. -/
def R45_statement : Prop :=
  ∀ {s : ℂ}, 1 < s.re → D40 s = LSeries copLambda s

/-- The source's displayed assertion (8.2), including its full convergence quantifier. -/
def R46_statement : Prop :=
  ∀ {s : ℂ}, 1 < s.re → D40 s = - deriv riemannZeta s / riemannZeta s -
    (Real.log 2 : ℂ) / ((2 : ℂ) ^ s - 1) -
    (Real.log 5 : ℂ) / ((5 : ℂ) ^ s - 1)















end LastDigitPaper.Series


