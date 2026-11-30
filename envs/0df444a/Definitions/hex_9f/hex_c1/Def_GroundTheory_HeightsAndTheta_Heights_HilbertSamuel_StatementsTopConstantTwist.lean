-- Prove2me | Definitions.hex_9f.hex_c1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTopConstantTwist
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTopConstantTwist
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:55:10.819974+00:00
-- url     : https://prove2.me/theorems/9fc15cf2-8464-569b-9b0b-673e2dc63b56
-- title:
--   Statements Top Constant Twist
-- statement:
--   Definitions and structural lemmas for Statements Top Constant Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsTopConstantTwist.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
def TopConstantTwist.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (D : ℕ)
    (A : HermLine ι) (c : ℝ) (II : IntersectionSystem),
    IsIntersectionSystem II → IsArithVar P (D + 1) → IsSmoothHerm A →
    II K ι P (D + 1) (fun _ => A.tensor (constLine c)) =
      II K ι P (D + 1) (fun _ => A) - ((D + 1 : ℕ) : ℝ) * c * geomDeg P A D
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


