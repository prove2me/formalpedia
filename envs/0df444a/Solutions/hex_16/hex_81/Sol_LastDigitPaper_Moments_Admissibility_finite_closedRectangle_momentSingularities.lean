-- Prove2me | solution 1 for LastDigitPaper.Moments.Admissibility.finite_closedRectangle_momentSingularities
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T19:42:05.052776+00:00
-- url     : https://prove2.me/submissions/b0e92d57-992f-4699-9a1a-11518bd8b9a8

import Mathlib
import Definitions.hex_74.hex_9e.Def_Paper_AdmissibilityFiniteIndices_Defs
import Definitions.hex_77.hex_c6.Def_Paper_Admissibility_Defs
import Definitions.hex_4d.hex_53.Def_Paper_ContourDefs_Defs
import Definitions.hex_8e.hex_f2.Def_Paper_Moments_Defs
import Theorems.hex_f1.hex_76.Thm_LastDigitPaper_Moments_Admissibility_finite_closedRectangle_correction_zeros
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
# Finite data and admissible rectangles for the corrected moments

This module supplies finite zero/correction-index lists from isolated zeros.  Its
rectangle construction avoids every relevant singularity on a bounded closed
rectangle, without a numerical perturbation or a zero-free assumption.
-/

open Complex Filter Set
open scoped Topology Interval Classical

namespace LastDigitPaper.Moments.Admissibility

open LastDigitPaper.Moments LastDigitPaper.Contour







































end LastDigitPaper.Moments.Admissibility


/-!
# Finite data and admissible rectangles for the corrected moments

This module supplies finite zero/correction-index lists from isolated zeros.  Its
rectangle construction avoids every relevant singularity on a bounded closed
rectangle, without a numerical perturbation or a zero-free assumption.
-/

open Complex Filter Set
open scoped Topology Interval Classical


open LastDigitPaper.Moments LastDigitPaper.Contour















open LastDigitPaper.Moments.Admissibility

lemma solution {C : Set ℂ} (hC : IsCompact C) :
    {x ∈ C | MomentSingularity x}.Finite := by
  have hz : {x ∈ C | riemannZeta x = 0}.Finite := by
    have h := hC.inter_riemannZetaZeros_finite
    convert h using 1
    ext u
    simp [mem_riemannZetaZeros]
  have hc := finite_closedRectangle_correction_zeros hC
  have hone : {x ∈ C | x = 1}.Finite :=
    (Set.finite_singleton (1 : ℂ)).subset (fun _ hx => hx.2)
  refine (hone.union (hz.union hc)).subset ?_
  intro x hx
  rcases hx.2 with h | h | h
  · exact Or.inl ⟨hx.1, h⟩
  · exact Or.inr (Or.inl ⟨hx.1, h⟩)
  · exact Or.inr (Or.inr ⟨hx.1, h⟩)
