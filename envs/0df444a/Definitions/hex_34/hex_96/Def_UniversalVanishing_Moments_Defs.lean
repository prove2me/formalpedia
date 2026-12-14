-- Prove2me | Definitions.hex_34.hex_96.Def_UniversalVanishing_Moments_Defs
-- name    : UniversalVanishing_Moments_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T17:05:11.896617+00:00
-- url     : https://prove2.me/theorems/349648ea-c066-5d00-9274-6a59a8d01f57
-- title:
--   UniversalVanishing Moments
-- statement:
--   Definitions for UniversalVanishing.Moments: MomentBoundaryAdmissible, RightHalfMomentRectangle, UniversalD40MomentVanishing
-- source:
--   Attached universal-vanishing-3.zip, normalized from UniversalVanishing.Moments; Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

import Mathlib
import Definitions.hex_74.hex_9e.Def_Paper_AdmissibilityFiniteIndices_Defs
import Definitions.hex_77.hex_c6.Def_Paper_Admissibility_Defs
import Definitions.hex_8e.hex_f2.Def_Paper_Moments_Defs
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
# The universal zeroth-moment condition for corrected D40

The natural zero-count conditions in `Counts.lean` do not use a residue axiom.
The identification of the *complex contour moment* with that count does use
E3, through the previously proved corrected R50 theorem.  This distinction is
kept visible in the axiom reports.
-/

open Complex Filter Set
open scoped Topology Classical

namespace UniversalVanishing

open ZeroCriteria LastDigitPaper.Moments LastDigitPaper.Moments.Admissibility
open LastDigitPaper.Contour

/-- Boundary admissibility for the corrected three-local-factor moment formula. -/
def MomentBoundaryAdmissible (z w : ℂ) : Prop :=
  ∀ x ∈ RectangleBoundary z w,
    riemannZeta x ≠ 0 ∧ x ≠ 1 ∧
      ∀ p k, IsSievePrime p → factor (p, k) x ≠ 0

/-- Every nontrivial rectangle in the open right half-strip, with every
perturbation allowed subject only to an admissible boundary. -/
def RightHalfMomentRectangle (z w : ℂ) : Prop :=
  (1 / 2 < z.re ∧ w.re < 1) ∧ (z.re < w.re ∧ z.im < w.im) ∧
    MomentBoundaryAdmissible z w

/-- **The remaining analytic target in formal form.**  This is not asserted as
a theorem.  Requiring it for every right-half rectangle and natural weight zero
is the universal vanishing of the zeroth corrected D40 moment. -/
def UniversalD40MomentVanishing : Prop :=
  ∀ z w : ℂ, RightHalfMomentRectangle z w →
    moment (correctionIndices z w) z w 0 = 0













end UniversalVanishing


