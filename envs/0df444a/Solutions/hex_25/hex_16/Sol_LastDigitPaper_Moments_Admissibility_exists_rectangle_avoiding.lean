-- Prove2me | solution 1 for LastDigitPaper.Moments.Admissibility.exists_rectangle_avoiding
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T17:43:40.599552+00:00
-- url     : https://prove2.me/submissions/a31464ee-30b4-4754-92e7-aec2c53cf583

import Mathlib
import Definitions.hex_4d.hex_53.Def_Paper_ContourDefs_Defs
import Theorems.hex_a8.hex_38.Thm_LastDigitPaper_Moments_Admissibility_exists_mem_Ioo_not_mem_finite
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
# Rectangular contours and correction lattices

The external residue input lives independently of the sieve series to avoid an
import cycle. The weight `s ^ j` in this and later contour modules is always a
natural power, not the complex-power operator `p ^ s` in a local Euler factor.
-/

open Complex Filter Set
open scoped Topology Interval

namespace LastDigitPaper.Contour

















lemma openRectangle_mem {z w x : ℂ} :
    x ∈ OpenRectangle z w ↔
      (z.re < x.re ∧ x.re < w.re) ∧ (z.im < x.im ∧ x.im < w.im) := by
  simp [OpenRectangle, Complex.mem_reProdIm, and_assoc]

lemma closedRectangle_mem {z w x : ℂ} :
    x ∈ ClosedRectangle z w ↔
      (z.re ≤ x.re ∧ x.re ≤ w.re) ∧ (z.im ≤ x.im ∧ x.im ≤ w.im) := by
  simp [ClosedRectangle, Complex.mem_reProdIm, and_assoc]









end LastDigitPaper.Contour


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


theorem solution {ρ : ℂ} {bad : Set ℂ} {a b c d : ℝ}
    (hfin : ((Set.Icc a b ×ℂ Set.Icc c d) ∩ bad).Finite)
    (ha : a < ρ.re) (hb : ρ.re < b) (hc : c < ρ.im) (hd : ρ.im < d) :
    ∃ z w : ℂ, z.re < w.re ∧ z.im < w.im ∧
      ρ ∈ OpenRectangle z w ∧
      ((z.re ∈ Set.Ioo a ρ.re ∧ w.re ∈ Set.Ioo ρ.re b) ∧
        (z.im ∈ Set.Ioo c ρ.im ∧ w.im ∈ Set.Ioo ρ.im d)) ∧
      ClosedRectangle z w ⊆ (Set.Icc a b ×ℂ Set.Icc c d) ∧
      ∀ x ∈ RectangleBoundary z w, x ∉ bad := by
  obtain ⟨x0, hx0, hx0bad⟩ := exists_mem_Ioo_not_mem_finite ha (hfin.image Complex.re)
  obtain ⟨x1, hx1, hx1bad⟩ := exists_mem_Ioo_not_mem_finite hb (hfin.image Complex.re)
  obtain ⟨y0, hy0, hy0bad⟩ := exists_mem_Ioo_not_mem_finite hc (hfin.image Complex.im)
  obtain ⟨y1, hy1, hy1bad⟩ := exists_mem_Ioo_not_mem_finite hd (hfin.image Complex.im)
  let z : ℂ := ⟨x0, y0⟩
  let w : ℂ := ⟨x1, y1⟩
  have hsub : ClosedRectangle z w ⊆ (Set.Icc a b ×ℂ Set.Icc c d) := by
    intro u hu
    rw [closedRectangle_mem] at hu
    rw [Complex.mem_reProdIm]
    change u.re ∈ Set.Icc x0 x1 ∧ u.im ∈ Set.Icc y0 y1 at hu
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact hx0.1.le.trans hu.1.1
    · exact hu.1.2.trans hx1.2.le
    · exact hy0.1.le.trans hu.2.1
    · exact hu.2.2.trans hy1.2.le
  have hopen : ρ ∈ OpenRectangle z w := by
    rw [openRectangle_mem]
    change (x0 < ρ.re ∧ ρ.re < x1) ∧ (y0 < ρ.im ∧ ρ.im < y1)
    exact ⟨⟨hx0.2, hx1.1⟩, ⟨hy0.2, hy1.1⟩⟩
  refine ⟨z, w, ?_, ?_, hopen, ?_, hsub, ?_⟩
  · exact hx0.2.trans hx1.1
  · exact hy0.2.trans hy1.1
  · change (x0 ∈ Set.Ioo a ρ.re ∧ x1 ∈ Set.Ioo ρ.re b) ∧
      (y0 ∈ Set.Ioo c ρ.im ∧ y1 ∈ Set.Ioo ρ.im d)
    exact ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  intro u hu hubad
  have huclosed : u ∈ ClosedRectangle z w := hu.1
  have huopen : u ∉ OpenRectangle z w := hu.2
  rw [closedRectangle_mem] at huclosed
  change u.re ∈ Set.Icc x0 x1 ∧ u.im ∈ Set.Icc y0 y1 at huclosed
  have hfinmem : u ∈ (Set.Icc a b ×ℂ Set.Icc c d) ∩ bad := ⟨hsub hu.1, hubad⟩
  have hcoord : u.re = x0 ∨ u.re = x1 ∨ u.im = y0 ∨ u.im = y1 := by
    by_contra hn
    simp only [not_or] at hn
    apply huopen
    rw [openRectangle_mem]
    exact ⟨⟨lt_of_le_of_ne huclosed.1.1 (Ne.symm hn.1),
      lt_of_le_of_ne huclosed.1.2 hn.2.1⟩,
      ⟨lt_of_le_of_ne huclosed.2.1 (Ne.symm hn.2.2.1),
        lt_of_le_of_ne huclosed.2.2 hn.2.2.2⟩⟩
  rcases hcoord with h | h | h | h
  · exact hx0bad ⟨u, hfinmem, h⟩
  · exact hx1bad ⟨u, hfinmem, h⟩
  · exact hy0bad ⟨u, hfinmem, h⟩
  · exact hy1bad ⟨u, hfinmem, h⟩
