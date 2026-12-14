-- Prove2me | solution 1 for LastDigitPaper.Moments.logDeriv_zeta_one
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T17:11:48.642592+00:00
-- url     : https://prove2.me/submissions/2b0d3916-e869-48af-aa6a-9b969f80fe3c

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
# Corrected contour moments (R50)

E3 supplies the general simple-pole residue theorem. The local pole and weight
computations below are proved. The index set for corrections is `{2,3,5}`, and
integer-index pairs preserve multiplicity at common points (notably at zero).
-/

open Complex Filter Set DirichletCharacter ArithmeticFunction
open scoped Topology Interval Classical

namespace LastDigitPaper.Moments

open LastDigitPaper.Series LastDigitPaper.Contour















































































































































end LastDigitPaper.Moments


/-!
# Corrected contour moments (R50)

E3 supplies the general simple-pole residue theorem. The local pole and weight
computations below are proved. The index set for corrections is `{2,3,5}`, and
integer-index pairs preserve multiplicity at common points (notably at zero).
-/

open Complex Filter Set DirichletCharacter ArithmeticFunction
open scoped Topology Interval Classical


open LastDigitPaper.Series LastDigitPaper.Contour
























































open LastDigitPaper.Moments

lemma solution {s : ℂ} (hs : s ≠ 1) (hzeta1 : riemannZeta₁ s ≠ 0) :
    logDeriv riemannZeta₁ s = logDeriv riemannZeta s + 1 / (s - 1) := by
  have hs0 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have hdinv : DifferentiableAt ℂ (fun y : ℂ => (y - 1)⁻¹) s :=
    (differentiableAt_id.sub_const 1).inv hs0
  have h := logDeriv_mul s (by simp [hs0]) hzeta1 hdinv (differentiable_riemannZeta₁ s)
  have hfun : (fun z : ℂ => (z - 1)⁻¹ * riemannZeta₁ z) =ᶠ[𝓝 s] riemannZeta := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hs] with z hz
    exact (riemannZeta_eq_inv_sub_mul hz).symm
  have hcongr := (logDeriv_congr_nhds hfun).self_of_nhds
  rw [hcongr] at h
  have hinv : logDeriv (fun y : ℂ => (y - 1)⁻¹) s = -(1 / (s - 1)) := by
    have hcomp := (hasDerivAt_inv (x := (s - 1)) hs0).comp s
      ((hasDerivAt_id s).sub_const 1)
    have hfun : (fun y : ℂ => (y - 1)⁻¹) =
        ((fun y : ℂ => y⁻¹) ∘ fun x : ℂ => x - 1) := by rfl
    have hdval := hcomp.deriv
    simp only [id_eq, mul_one] at hdval
    rw [logDeriv_apply, hfun, hdval]
    field_simp [hs0]
  rw [hinv] at h
  calc
    logDeriv riemannZeta₁ s =
        (-(1 / (s - 1)) + logDeriv riemannZeta₁ s) + 1 / (s - 1) := by ring
    _ = logDeriv riemannZeta s + 1 / (s - 1) := by rw [← h]
