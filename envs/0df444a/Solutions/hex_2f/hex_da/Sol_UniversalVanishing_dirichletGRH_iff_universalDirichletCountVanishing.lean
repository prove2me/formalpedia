-- Prove2me | solution 1 for UniversalVanishing.dirichletGRH_iff_universalDirichletCountVanishing
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T19:41:09.627083+00:00
-- url     : https://prove2.me/submissions/8e3bf7c2-5c1e-4919-8bd1-2899dbd4d34f

import Mathlib
import Definitions.hex_af.hex_bc.Def_UniversalVanishing_Counts_Defs
import Definitions.hex_cd.hex_0a.Def_ZeroCriteria_Defs
import Theorems.hex_69.hex_86.Thm_UniversalVanishing_dirichlet_hasFiniteRectangleZeroData
import Theorems.hex_8f.hex_8c.Thm_UniversalVanishing_dirichlet_positiveNontrivialZeroOrders
import Theorems.hex_49.hex_e7.Thm_UniversalVanishing_universalCountVanishing_iff_noRightRectangleZeros
import Theorems.hex_d9.hex_c6.Thm_ZeroCriteria_dirichletGRH_iff_noRightRectangleZeros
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
# Universal zero-count vanishing

`UniversalCountVanishing` is a condition on *all* finite zero multisets in all
right-half-strip rectangles.  It is not an assertion that the condition holds.
This file proves the nonnegative-count equivalence, and specializes it to RH
and Dirichlet GRH using the existing functional-equation criteria.
-/

open Complex Filter Set
open scoped Topology

namespace UniversalVanishing

open ZeroCriteria



































end UniversalVanishing


/-!
# Universal zero-count vanishing

`UniversalCountVanishing` is a condition on *all* finite zero multisets in all
right-half-strip rectangles.  It is not an assertion that the condition holds.
This file proves the nonnegative-count equivalence, and specializes it to RH
and Dirichlet GRH using the existing functional-equation criteria.
-/

open Complex Filter Set
open scoped Topology


open ZeroCriteria

































open UniversalVanishing


theorem solution :
    DirichletGRH ↔ UniversalDirichletCountVanishing := by
  rw [dirichletGRH_iff_noRightRectangleZeros]
  constructor
  · intro h q _ χ
    exact (universalCountVanishing_iff_noRightRectangleZeros
      (dirichlet_positiveNontrivialZeroOrders χ)
      (dirichlet_hasFiniteRectangleZeroData χ)).mpr (h χ)
  · intro h q _ χ
    exact (universalCountVanishing_iff_noRightRectangleZeros
      (dirichlet_positiveNontrivialZeroOrders χ)
      (dirichlet_hasFiniteRectangleZeroData χ)).mp (h χ)
