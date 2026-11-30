-- Prove2me | Definitions.hex_c1.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftIntersectionPolynomial
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftIntersectionPolynomial
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:25:58.341303+00:00
-- url     : https://prove2.me/theorems/c1299089-6527-5d56-b856-4871adc170d9
-- title:
--   Statements Shift Intersection Polynomial
-- statement:
--   Definitions and structural lemmas for Statements Shift Intersection Polynomial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsShiftIntersectionPolynomial.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_04.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsSemipositiveRelTrivLine
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory
noncomputable section
def ShiftIntersectionPolynomial.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (II : IntersectionSystem) (P : Ideal (MRing ι))
    (n : ℕ) (A B : HermLine ι),
    IsIntersectionSystem II → IsArithVar P n → IsSmoothHerm A → IsSmoothHerm B →
    ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧ p.coeff n = II K ι P n (fun _ => A) ∧
      ∀ q : ℕ, II K ι P n (fun _ => HermLine.zcomb A B (q : ℤ) 1) = p.eval (q : ℝ)
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


