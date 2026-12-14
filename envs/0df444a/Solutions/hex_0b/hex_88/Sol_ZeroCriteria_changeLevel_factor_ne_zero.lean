-- Prove2me | solution 1 for ZeroCriteria.changeLevel_factor_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T17:37:15.454113+00:00
-- url     : https://prove2.me/submissions/e695eb82-ecc5-4002-9a64-ae6176282b78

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
# Right-half-strip criteria for RH and Dirichlet GRH

The target proved below is an equivalence between absence of zeros in every
rectangle inside the right half critical strip and every nontrivial zero lying
on the critical line. It is a criterion, not a proof of RH or GRH.
-/

namespace ZeroCriteria






























































end ZeroCriteria













/-!
# Right-half-strip criteria for RH and Dirichlet GRH

The target proved below is an equivalence between absence of zeros in every
rectangle inside the right half critical strip and every nontrivial zero lying
on the critical line. It is a criterion, not a proof of RH or GRH.
-/



















































open ZeroCriteria


lemma solution {q c : ℕ} [NeZero q] [NeZero c]
    (χ : DirichletCharacter ℂ c) {s : ℂ} (hs : 0 < s.re) :
    ∏ p ∈ q.primeFactors, (1 - χ (p : ZMod c) * (p : ℂ) ^ (-s)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp
  by_cases hpc : p ∣ c
  · have hnotunit : ¬ IsUnit (p : ZMod c) := by
      rw [ZMod.isUnit_iff_coprime]
      rw [Nat.Prime.not_coprime_iff_dvd]
      exact ⟨p, hpPrime, dvd_refl p, hpc⟩
    rw [MulChar.map_nonunit _ hnotunit]
    simp
  · have hcop : Nat.Coprime p c := hpPrime.coprime_iff_not_dvd.mpr hpc
    have hunit : IsUnit (p : ZMod c) :=
      (ZMod.isUnit_iff_coprime p c).mpr hcop
    obtain ⟨u, hu⟩ := hunit
    have hcharNorm : ‖χ (p : ZMod c)‖ = 1 := by
      rw [← hu]
      exact χ.unit_norm_eq_one u
    have hpReal : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpPrime.one_lt
    have hnorm : ‖χ (p : ZMod c) * (p : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_mul, hcharNorm, one_mul,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_mem_primeFactors hp) (-s)]
      apply Real.rpow_lt_one_of_one_lt_of_neg hpReal
      simp only [Complex.neg_re]
      linarith [hs]
    apply sub_ne_zero_of_ne
    intro heq
    have hnormOne : ‖χ (p : ZMod c) * (p : ℂ) ^ (-s)‖ = 1 := by
      rw [← heq, norm_one]
    linarith
