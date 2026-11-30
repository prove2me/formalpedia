-- Prove2me | Definitions.hex_68.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConstantShift
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConstantShift
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:54:43.196053+00:00
-- url     : https://prove2.me/theorems/68590134-57f2-5e8d-a1ed-b4156822771b
-- title:
--   Statements Constant Shift
-- statement:
--   Definitions and structural lemmas for Statements Constant Shift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsConstantShift.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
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
section Def
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
def HermLine.constShift (A : HermLine ι) (η : ℝ) : HermLine ι :=
  A.tensor (HermLine.ofWeight (fun _ => η) (fun _ _ _ => rfl))
end Def
def ConstantShift.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (I : Ideal (MRing ι) → (n : ℕ) → (Fin n → HermLine ι) → ℝ) (P : Ideal (MRing ι)) (D : ℕ)
    (A : HermLine ι) (η : ℝ),
    IsIntersectionFamily I → IsArithVar P (D + 1) → IsSmoothHerm A →
    I P (D + 1) (fun _ => HermLine.constShift A η) =
      I P (D + 1) (fun _ => A) - ((D : ℝ) + 1) * η * geomDeg P A D
section Inhabitants
open ProjLine
end Inhabitants
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


