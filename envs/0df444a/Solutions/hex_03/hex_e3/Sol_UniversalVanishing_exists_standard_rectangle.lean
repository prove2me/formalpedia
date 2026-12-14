-- Prove2me | solution 1 for UniversalVanishing.exists_standard_rectangle
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T18:12:57.41873+00:00
-- url     : https://prove2.me/submissions/58888634-a411-4199-8393-31fd34208bdc

import Mathlib
import Definitions.hex_4d.hex_53.Def_Paper_ContourDefs_Defs
import Definitions.hex_cd.hex_0a.Def_ZeroCriteria_Defs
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











end LastDigitPaper.Contour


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


lemma solution {z w ρ : ℂ} (hz : 1 / 2 < z.re) (hw : w.re < 1)
    (hzw : z.re < w.re ∧ z.im < w.im) (hρ : ρ ∈ OpenRectangle z w) :
    ∃ ε T : ℝ, 0 < ε ∧ ε < 1 / 4 ∧ 0 < T ∧ ρ ∈ ZeroCriteria.Rectangle ε T := by
  rw [openRectangle_mem] at hρ
  let ε := min ((z.re - 1 / 2) / 2) ((1 - w.re) / 2)
  let T := max |z.im| |w.im| + 1
  have hε : 0 < ε := by
    dsimp [ε]
    exact lt_min (half_pos (by linarith)) (half_pos (by linarith))
  have hεtop : ε < 1 / 4 := by
    have hle := min_le_right ((z.re - 1 / 2) / 2) ((1 - w.re) / 2)
    dsimp [ε] at hle ⊢
    have hz' : z.re < 1 := hzw.1.trans hw
    linarith
  have habs : |ρ.im| ≤ max |z.im| |w.im| := by
    by_cases h : 0 ≤ ρ.im
    · rw [abs_of_nonneg h]
      exact (hρ.2.2.le.trans (le_abs_self w.im)).trans (le_max_right _ _)
    · rw [abs_of_neg (lt_of_not_ge h)]
      have hzabs := neg_abs_le z.im
      have hm := le_max_left |z.im| |w.im|
      linarith
  refine ⟨ε, T, hε, hεtop, by dsimp [T]; positivity, ?_⟩
  have hleft := min_le_left ((z.re - 1 / 2) / 2) ((1 - w.re) / 2)
  have hright := min_le_right ((z.re - 1 / 2) / 2) ((1 - w.re) / 2)
  change (1 / 2 + ε < ρ.re ∧ ρ.re < 1 - ε ∧ |ρ.im| < T)
  dsimp [ε, T]
  refine ⟨?_, ?_, ?_⟩
  · have heq : (z.re - 1 / 2) / 2 < z.re - 1 / 2 := half_lt_self (by linarith)
    linarith
  · have heq : (1 - w.re) / 2 < 1 - w.re := half_lt_self (by linarith)
    linarith
  · linarith
