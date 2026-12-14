-- Prove2me | solution 1 for LastDigitPaper.Moments.Admissibility.finite_closedRectangle_factor_zeros
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T16:44:36.665285+00:00
-- url     : https://prove2.me/submissions/b856f6e3-0346-47a2-89d8-c2e044ea2494

import Mathlib
import Definitions.hex_4d.hex_53.Def_Paper_ContourDefs_Defs
import Definitions.hex_8e.hex_f2.Def_Paper_Moments_Defs
import Theorems.hex_37.hex_9d.Thm_LastDigitPaper_Moments_Admissibility_factor_two_ne_zero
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



























lemma analyticAt_one_sub_cpow_neg {p : ℕ} (hp : 0 < p) (s : ℂ) :
    AnalyticAt ℂ (fun y : ℂ => 1 - (p : ℂ) ^ (-y)) s := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  exact ((differentiable_id.neg.const_cpow (.inl hp0)).const_sub 1).analyticAt s



lemma analyticAt_factor {q : ℕ × ℤ} (hp : IsSievePrime q.1) (s : ℂ) :
    AnalyticAt ℂ (factor q) s := by
  have hp' : 0 < q.1 := by simp only [IsSievePrime] at hp; omega
  exact analyticAt_one_sub_cpow_neg hp' s















































































































end LastDigitPaper.Moments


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

lemma solution {p : ℕ} (hp : IsSievePrime p) (k : ℤ)
    {C : Set ℂ} (hC : IsCompact C) :
    {x ∈ C | factor (p, k) x = 0}.Finite := by
  have hana : AnalyticOnNhd ℂ (factor (p, k)) Set.univ :=
    fun x _ => analyticAt_factor hp x
  have hco := hana.preimage_zero_mem_codiscrete (factor_two_ne_zero hp k)
  rw [mem_codiscrete'] at hco
  have hclosed : IsClosed ((factor (p, k)) ⁻¹' {0}) := by
    simpa using hco.1.isClosed_compl
  have hdiscrete : IsDiscrete ((factor (p, k)) ⁻¹' {0}) := by
    simpa using hco.2
  have hfin := (hC.inter_right hclosed).finite (hdiscrete.mono Set.inter_subset_right)
  convert hfin using 1
  ext u
  simp
