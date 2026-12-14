-- Prove2me | solution 1 for UniversalVanishing.universalD40MomentVanishing_iff_universalCountVanishing
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T19:52:53.501609+00:00
-- url     : https://prove2.me/submissions/dd47b547-179d-465e-9958-4299255e29ba

import Mathlib
import Definitions.hex_af.hex_bc.Def_UniversalVanishing_Counts_Defs
import Definitions.hex_34.hex_96.Def_UniversalVanishing_Moments_Defs
import Definitions.hex_cd.hex_0a.Def_ZeroCriteria_Defs
import Theorems.hex_7d.hex_c6.Thm_UniversalVanishing_noRightRectangleZeros_of_universalD40MomentVanishing
import Theorems.hex_49.hex_e7.Thm_UniversalVanishing_universalCountVanishing_iff_noRightRectangleZeros
import Theorems.hex_e9.hex_64.Thm_UniversalVanishing_universalD40MomentVanishing_of_noRightRectangleZeros
import Theorems.hex_2c.hex_0c.Thm_UniversalVanishing_zeta_hasFiniteRectangleZeroData
import Theorems.hex_1d.hex_40.Thm_UniversalVanishing_zeta_positiveNontrivialZeroOrders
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



















end UniversalVanishing


/-!
# The universal zeroth-moment condition for corrected D40

The natural zero-count conditions in `Counts.lean` do not use a residue axiom.
The identification of the *complex contour moment* with that count does use
E3, through the previously proved corrected R50 theorem.  This distinction is
kept visible in the axiom reports.
-/

open Complex Filter Set
open scoped Topology Classical


open ZeroCriteria LastDigitPaper.Moments LastDigitPaper.Moments.Admissibility
open LastDigitPaper.Contour















open UniversalVanishing


theorem solution :
    UniversalD40MomentVanishing ↔ UniversalCountVanishing riemannZeta := by
  rw [universalCountVanishing_iff_noRightRectangleZeros
    zeta_positiveNontrivialZeroOrders zeta_hasFiniteRectangleZeroData]
  exact ⟨noRightRectangleZeros_of_universalD40MomentVanishing,
    universalD40MomentVanishing_of_noRightRectangleZeros⟩
