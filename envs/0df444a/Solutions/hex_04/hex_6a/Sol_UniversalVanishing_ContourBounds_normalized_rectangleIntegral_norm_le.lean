-- Prove2me | solution 1 for UniversalVanishing.ContourBounds.normalized_rectangleIntegral_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T19:02:09.799357+00:00
-- url     : https://prove2.me/submissions/535c4397-3def-4e56-9418-ad886fcaf0ef

import Mathlib
import Definitions.hex_4d.hex_53.Def_Paper_ContourDefs_Defs
import Theorems.hex_7c.hex_5c.Thm_UniversalVanishing_ContourBounds_rectangleIntegral_norm_le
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
# Local contour-tail estimates on a bounded rectangle

These estimates are proved without E4/E5.  They are boundary-length bounds,
not a uniform estimate as the height tends to infinity and not a proof of RH.
-/

open Complex Filter Set
open scoped Topology Interval Classical

namespace UniversalVanishing.ContourBounds

open LastDigitPaper.Contour LastDigitPaper.Moments
open LastDigitPaper.Moments.Admissibility UniversalVanishing



















end UniversalVanishing.ContourBounds


/-!
# Local contour-tail estimates on a bounded rectangle

These estimates are proved without E4/E5.  They are boundary-length bounds,
not a uniform estimate as the height tends to infinity and not a proof of RH.
-/

open Complex Filter Set
open scoped Topology Interval Classical


open LastDigitPaper.Contour LastDigitPaper.Moments
open LastDigitPaper.Moments.Admissibility UniversalVanishing













open UniversalVanishing.ContourBounds

lemma solution {f : ℂ → ℂ} {z w : ℂ} {M : ℝ}
    (hzw : z.re ≤ w.re ∧ z.im ≤ w.im)     (hbound : ∀ x ∈ RectangleBoundary z w, ‖f x‖ ≤ M) :
    ‖twoPiIInv * rectangleIntegral f z w‖ ≤
      (2 * Real.pi)⁻¹ * (M * (2 * (w.re - z.re) + 2 * (w.im - z.im))) := by
  have hnorm : ‖twoPiIInv‖ = (2 * Real.pi)⁻¹ := by
    simp [twoPiIInv, Real.pi_pos.le, Complex.norm_I]
  rw [norm_mul, hnorm]
  have ht := rectangleIntegral_norm_le hzw hbound
  exact mul_le_mul_of_nonneg_left ht (by positivity)
