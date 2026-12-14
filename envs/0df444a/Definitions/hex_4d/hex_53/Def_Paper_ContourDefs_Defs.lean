-- Prove2me | Definitions.hex_4d.hex_53.Def_Paper_ContourDefs_Defs
-- name    : Paper_ContourDefs_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T15:40:51.080698+00:00
-- url     : https://prove2.me/theorems/4d53729f-4672-5241-bd52-54bb4f5ed5ac
-- title:
--   Paper ContourDefs
-- statement:
--   Definitions for Paper.ContourDefs: ClosedRectangle, IsSievePrime, OpenRectangle, RectangleBoundary, correctionPoint, instDecidableIsSievePrime, rectangleIntegral, twoPiIInv
-- source:
--   Attached universal-vanishing-3.zip, normalized from Paper.ContourDefs; Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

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
# Rectangular contours and correction lattices

The external residue input lives independently of the sieve series to avoid an
import cycle. The weight `s ^ j` in this and later contour modules is always a
natural power, not the complex-power operator `p ^ s` in a local Euler factor.
-/

open Complex Filter Set
open scoped Topology Interval

namespace LastDigitPaper.Contour

/-- The bounded open rectangle with lower-left `z` and upper-right `w`. -/
def OpenRectangle (z w : ℂ) : Set ℂ := Set.Ioo z.re w.re ×ℂ Set.Ioo z.im w.im

/-- Its closed counterpart. -/
def ClosedRectangle (z w : ℂ) : Set ℂ := Set.Icc z.re w.re ×ℂ Set.Icc z.im w.im

/-- The geometric boundary, rather than a set of allowed singular points. -/
def RectangleBoundary (z w : ℂ) : Set ℂ := ClosedRectangle z w \ OpenRectangle z w

/-- The positive-oriented rectangle integral used by Mathlib's rectangular
Cauchy–Goursat theorem. -/
noncomputable def rectangleIntegral (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * Complex.I)) -
    (∫ x : ℝ in z.re..w.re, f (x + w.im * Complex.I)) +
    Complex.I • (∫ y : ℝ in z.im..w.im, f (w.re + y * Complex.I)) -
    Complex.I • (∫ y : ℝ in z.im..w.im, f (z.re + y * Complex.I))

/-- The normalizer $1/(2πi)$. -/
noncomputable def twoPiIInv : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹

/-- A lattice point of the correction factor at a positive natural `p`.
The definition accepts arbitrary `p`; the sieve application restricts it to
`{2,3,5}`. Integer `k = 0` is included, so all three families share a pole at
`s = 0`, with multiplicity retained by their index set. -/
noncomputable def correctionPoint (p : ℕ) (k : ℤ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) / (Real.log p : ℂ)

/-- `p = 2, 3`, or `5`, represented without a prime-subtype assumption. -/
def IsSievePrime (p : ℕ) : Prop := p = 2 ∨ p = 3 ∨ p = 5

instance (p : ℕ) : Decidable (IsSievePrime p) := by
  unfold IsSievePrime
  infer_instance













end LastDigitPaper.Contour


