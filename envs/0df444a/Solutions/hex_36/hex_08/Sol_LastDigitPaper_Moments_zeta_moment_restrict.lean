-- Prove2me | solution 1 for LastDigitPaper.Moments.zeta_moment_restrict
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T18:53:38.875067+00:00
-- url     : https://prove2.me/submissions/d348da56-88da-4f3e-9607-b8a8e04fe676

import Mathlib
import Definitions.hex_4d.hex_53.Def_Paper_ContourDefs_Defs
import Definitions.hex_8e.hex_f2.Def_Paper_Moments_Defs
import Theorems.hex_d7.hex_28.Thm_LastDigitPaper_Moments_factor_zero_iff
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

























lemma factor_zero_at_lattice {p : ℕ} (hp : IsSievePrime p) (k : ℤ) :
    factor (p, k) (correctionPoint p k) = 0 :=
  (factor_zero_iff hp k _).mpr ⟨k, rfl⟩





































lemma analyticOrderNatAt_of_ne_zero {f : ℂ → ℂ} {x : ℂ}
    (hf : AnalyticAt ℂ f x) (hne : f x ≠ 0) : analyticOrderNatAt f x = 0 := by
  have hz := hf.analyticOrderAt_eq_zero.mpr hne
  simp [analyticOrderNatAt, hz]













lemma correctionPoint_ne_one {p : ℕ} (hp : IsSievePrime p) (k : ℤ) :
    correctionPoint p k ≠ 1 := by
  intro h
  have hf := factor_zero_at_lattice hp k
  rw [h] at hf
  have hnom : factor (p, k) (1 : ℂ) ≠ 0 := by
    rw [factor, Complex.cpow_neg, Complex.cpow_one]
    rcases hp with h | h | h <;> simp [h] <;> norm_num
  exact hnom hf























lemma correctionImage_open {K : Finset (ℕ × ℤ)} {z w : ℂ}
    (hK : ∀ p k, (p, k) ∈ K ↔ IsSievePrime p ∧ correctionPoint p k ∈ OpenRectangle z w)
    {x : ℂ} (hx : x ∈ correctionImage K) : x ∈ OpenRectangle z w := by
  rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
  exact ((hK q.1 q.2).mp hq).2

lemma correctionImage_ne_one {K : Finset (ℕ × ℤ)}
    (hK : ∀ q ∈ K, IsSievePrime q.1) {x : ℂ} (hx : x ∈ correctionImage K) : x ≠ 1 := by
  rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
  exact correctionPoint_ne_one (hK q hq) q.2







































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

lemma solution {K : Finset (ℕ × ℤ)} {Z : Finset ℂ} {z w : ℂ}
    (hK : ∀ p k, (p, k) ∈ K ↔ IsSievePrime p ∧ correctionPoint p k ∈ OpenRectangle z w)
    (hZ : ∀ ρ, ρ ∈ Z ↔ ρ ∈ OpenRectangle z w ∧ riemannZeta ρ = 0 ∧ ρ ≠ 1)
    (j : ℕ) :
    (∑ x ∈ Z ∪ correctionImage K, (analyticOrderNatAt riemannZeta x : ℂ) * x ^ j) =
      ∑ x ∈ Z, (analyticOrderNatAt riemannZeta x : ℂ) * x ^ j := by
  symm
  apply Finset.sum_subset Finset.subset_union_left
  intro x hx hxnZ
  have hi : x ∈ correctionImage K := by
    rcases Finset.mem_union.mp hx with hz | hi
    · exact (hxnZ hz).elim
    · exact hi
  have hx1 := correctionImage_ne_one (fun q hq => ((hK q.1 q.2).mp hq).1) hi
  have hz : riemannZeta x ≠ 0 := by
    intro hz0
    exact hxnZ ((hZ x).mpr ⟨correctionImage_open hK hi, hz0, hx1⟩)
  rw [analyticOrderNatAt_of_ne_zero
    (differentiableOn_riemannZeta.analyticAt (isOpen_compl_singleton.mem_nhds hx1)) hz]
  simp
