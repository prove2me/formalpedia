-- Prove2me | Definitions.hex_8e.hex_f2.Def_Paper_Moments_Defs
-- name    : Paper_Moments_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T15:52:59.202018+00:00
-- url     : https://prove2.me/theorems/8ef2b5fc-58b7-53a4-a8cd-7302b24a7cec
-- title:
--   Paper Moments
-- statement:
--   Definitions for Paper.Moments: D40Continuation, auxiliary, auxiliaryCorrectionIndices, correctionImage, factor, finiteD40, moment, principalPoles, residuePoles
-- source:
--   Attached universal-vanishing-3.zip, normalized from Paper.Moments; Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

import Mathlib
import Definitions.hex_4d.hex_53.Def_Paper_ContourDefs_Defs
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
# Corrected contour moments (R50)

E3 supplies the general simple-pole residue theorem. The local pole and weight
computations below are proved. The index set for corrections is `{2,3,5}`, and
integer-index pairs preserve multiplicity at common points (notably at zero).
-/

open Complex Filter Set DirichletCharacter ArithmeticFunction
open scoped Topology Interval Classical

namespace LastDigitPaper.Moments

open LastDigitPaper.Series LastDigitPaper.Contour

/-- A point-indexed local exponential factor. -/
noncomputable def factor (q : ℕ × ℤ) (s : ℂ) : ℂ := (1 - (q.1 : ℂ) ^ (-s))

/-- The entire auxiliary function whose zeros account for zeta zeros, the
principal pole, and all selected correction poles, with multiplicity. -/
noncomputable def auxiliary (K : Finset (ℕ × ℤ)) : ℂ → ℂ :=
  riemannZeta₁ * fun s => ∏ q ∈ K, factor q s

/-- The corrected global meromorphic continuation from I8. -/
noncomputable def D40Continuation (s : ℂ) : ℂ :=
  - deriv riemannZeta s / riemannZeta s -
    (Real.log 2 : ℂ) / ((2 : ℂ) ^ s - 1) -
    (Real.log 3 : ℂ) / ((3 : ℂ) ^ s - 1) -
    (Real.log 5 : ℂ) / ((5 : ℂ) ^ s - 1)

/-- A finite correction-index truncation, containing all poles relevant to a
chosen rectangle. -/
noncomputable def finiteD40 (K : Finset (ℕ × ℤ)) (s : ℂ) : ℂ :=
  - deriv riemannZeta s / riemannZeta s - ∑ q ∈ K, (Real.log q.1 : ℂ) / ((q.1 : ℂ) ^ s - 1)

/-- The original moment expression, specialized to all corrections present in
the bounded region. -/
noncomputable def moment (K : Finset (ℕ × ℤ)) (z w : ℂ) (j : ℕ) : ℂ :=
  (if (1 : ℂ) ∈ OpenRectangle z w then 1 else 0) -
    ∑ q ∈ K, (correctionPoint q.1 q.2) ^ j -
    twoPiIInv * rectangleIntegral (fun s => s ^ j * D40Continuation s) z w

















































































/-- The exact correction indices in an admissible rectangle and one auxiliary
Euler factor for each of their prime bases. -/
noncomputable def correctionImage (K : Finset (ℕ × ℤ)) : Finset ℂ :=
  K.image fun q => correctionPoint q.1 q.2

noncomputable def auxiliaryCorrectionIndices (_K : Finset (ℕ × ℤ)) : Finset (ℕ × ℤ) :=
  {(2, 0), (3, 0), (5, 0)}
























noncomputable def principalPoles (z w : ℂ) : Finset ℂ :=
  if (1 : ℂ) ∈ OpenRectangle z w then {1} else ∅

noncomputable def residuePoles (Z _K : Finset ℂ) (Kidx : Finset (ℕ × ℤ)) (z w : ℂ) : Finset ℂ :=
  (Z ∪ correctionImage Kidx) ∪ principalPoles z w






















end LastDigitPaper.Moments


