-- Prove2me | Definitions.hex_d9.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveRatSectionSum
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveRatSectionSum
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:52:16.149179+00:00
-- url     : https://prove2.me/theorems/d931a836-a9d1-57e4-a98f-ce7a7918d78b
-- title:
--   Statements Curve Rat Section Sum
-- statement:
--   Definitions and structural lemmas for Statements Curve Rat Section Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsCurveRatSectionSum.lean

import Mathlib
import Definitions.hex_0e.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveSectionSupLower
import Definitions.hex_f4.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsArith
import Definitions.hex_24.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_HeightPtsIntegralPoints
import Definitions.hex_e3.hex_da.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_IsRatSectionOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
def ratLogNormPow {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] (A : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) (n : ℕ)
    (g h : MRing ι) (z : (Σ k, ι k) → ℂ) : ℝ :=
  Real.log (‖eval z (map (Int.castRingHom ℂ) g)‖ / (‖eval z (map (Int.castRingHom ℂ) h)‖ * A.h z ^ n))
def CurveRatSectionSum.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (A : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) (II : IntersectionSystem),
    IsIntersectionSystem II → IsArithVar (mCoordIdeal y) 1 → IsSmoothHerm A →
    ∀ (n : ℕ) (dg dh : K → ℕ) (g h : MRing ι), IsMultiHomog g dg → IsMultiHomog h dh →
      (∀ k, (dg k : ℤ) = dh k + n * A.a k) → aeval y g ≠ 0 → aeval y h ≠ 0 →
      (n : ℝ) * II K ι (mCoordIdeal y) 1 (fun _ => A) =
        vertR (mCoordIdeal y) (Fin.elim0 : Fin 0 → ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) g -
          vertR (mCoordIdeal y) (Fin.elim0 : Fin 0 → ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) h -
          ∑ᶠ q : projPts (mCoordIdeal y), ratLogNormPow A n g h (Quot.out q : mcPts (mCoordIdeal y))
end
end GroundTheory.Heights₂.Heights.Targets


