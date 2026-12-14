-- Prove2me | Definitions.hex_af.hex_bc.Def_UniversalVanishing_Counts_Defs
-- name    : UniversalVanishing_Counts_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T15:53:21.545835+00:00
-- url     : https://prove2.me/theorems/afbc1452-8844-5efa-ad26-83d14ab3aa4f
-- title:
--   UniversalVanishing Counts
-- statement:
--   Definitions for UniversalVanishing.Counts: HasFiniteRectangleZeroData, PositiveNontrivialZeroOrders, RectangleZeroSpec, UniversalCountVanishing, UniversalDirichletCountVanishing
-- source:
--   Attached universal-vanishing-3.zip, normalized from UniversalVanishing.Counts; Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

import Mathlib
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

/-- This predicate packages the standard fact needed to read a vanishing sum of
analytic orders as absence of zeros.  The finite-order part is essential. -/
def PositiveNontrivialZeroOrders (f : ℂ → ℂ) : Prop :=
  ∀ ρ, NontrivialZero f ρ → 0 < analyticOrderNatAt f ρ

/-- `Z` is the exact finite list of distinct nontrivial zeros of `f` in the
specified right-half-strip rectangle, before summing their multiplicities. -/
def RectangleZeroSpec (f : ℂ → ℂ) (ε T : ℝ) (Z : Finset ℂ) : Prop :=
  ∀ ρ, ρ ∈ Z ↔ NontrivialZero f ρ ∧ ρ ∈ ZeroCriteria.Rectangle ε T

/-- The universal finite zero-count condition, for every margin, height, and
exact finite zero list.  No bounded or example rectangle is privileged. -/
def UniversalCountVanishing (f : ℂ → ℂ) : Prop :=
  ∀ ε, 0 < ε → ε < 1 / 4 → ∀ T, 0 < T → ∀ Z : Finset ℂ,
    RectangleZeroSpec f ε T Z →
      ∑ ρ ∈ Z, analyticOrderNatAt f ρ = 0

/-- The all-character version: every modulus and every Dirichlet character,
not only the four characters of modulus ten. -/
def UniversalDirichletCountVanishing : Prop :=
  ∀ ⦃q : ℕ⦄ [_inst : NeZero q] (χ : DirichletCharacter ℂ q),
    UniversalCountVanishing (DirichletCharacter.LFunction χ)



/-- The bounded zero data needed to turn the universal finite-list statement
into pointwise zero-freeness.  This is proved below, not assumed for L-functions. -/
def HasFiniteRectangleZeroData (f : ℂ → ℂ) : Prop :=
  ∀ ε, 0 < ε → ε < 1 / 4 → ∀ T, 0 < T →
    ∃ Z : Finset ℂ, RectangleZeroSpec f ε T Z























end UniversalVanishing


