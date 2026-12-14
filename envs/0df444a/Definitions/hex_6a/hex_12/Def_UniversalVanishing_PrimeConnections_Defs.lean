-- Prove2me | Definitions.hex_6a.hex_12.Def_UniversalVanishing_PrimeConnections_Defs
-- name    : UniversalVanishing_PrimeConnections_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T15:54:14.4562+00:00
-- url     : https://prove2.me/theorems/6a12bea5-4bbd-557b-b80c-1d4a378402cb
-- title:
--   UniversalVanishing PrimeConnections
-- statement:
--   Definitions for UniversalVanishing.PrimeConnections: coprimePsi, nonCoprimePsi, psiSelect, residuePsi, truncatedD10, truncatedResidueD
-- source:
--   Attached universal-vanishing-3.zip, normalized from UniversalVanishing.PrimeConnections; Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

import Mathlib
import Mathlib.NumberTheory.Chebyshev
import Definitions.hex_4c.hex_8d.Def_Paper_Series_Defs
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
# Exact finite connections to π and ψ

This module separates two facts:

* universal zero-count/moment vanishing is *equivalent* to RH/GRH;
* the finite Dirichlet-sum, Chebyshev and sieve identities below are exact and
  unconditional.

It does not infer a square-root error estimate for ψ or π: that would require
the separate explicit formula, contour tails, and convergence analysis.
-/

open ArithmeticFunction DirichletCharacter Real Finset
open scoped Nat.Prime Chebyshev Topology Interval Classical

namespace UniversalVanishing.PrimeConnections

open LastDigitPaper.Series

/-- The von Mangoldt sum over a decidable index predicate. -/
noncomputable def psiSelect (P : ℕ → Prop) [DecidablePred P] (x : ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊, if P n then Λ n else 0

/-- The coprime-to-10 part of ψ.  It includes powers of three. -/
noncomputable def coprimePsi (x : ℝ) : ℝ := psiSelect (fun n => n.Coprime 10) x

/-- The non-coprime part, containing every surviving prime power with base 2
or 5, not merely the two primes themselves. -/
noncomputable def nonCoprimePsi (x : ℝ) : ℝ :=
  psiSelect (fun n => ¬ n.Coprime 10) x

/-- The contribution supported on `n % 10 = u % 10`. -/
noncomputable def residuePsi (u : ℕ) (x : ℝ) : ℝ :=
  psiSelect (fun n => n % 10 = u % 10) x











/-- The truncated `D10` Dirichlet sum. -/
noncomputable def truncatedD10 (s : ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊, LSeries.term copLambda s n

/-- The truncated residue-class Dirichlet sum, using the prime power's own
residue modulo ten. -/
noncomputable def truncatedResidueD (u : ℕ) (s : ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊,
    LSeries.term (fun n => if n % 10 = u % 10 then (Λ n : ℂ) else 0) s n





























end UniversalVanishing.PrimeConnections


