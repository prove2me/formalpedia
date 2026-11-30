-- Prove2me | Definitions.hex_f3.hex_c6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_IntegrableNormPowMulExpNegMulNormSq
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_IntegrableNormPowMulExpNegMulNormSq
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T15:33:33.468467+00:00
-- url     : https://prove2.me/theorems/f3c6e20a-1a67-4d0f-bc69-86b508f9f0b3
-- title:
--   Integrable Norm Pow Mul Exp Neg Mul Norm Sq
-- statement:
--   Definitions and structural lemmas for Integrable Norm Pow Mul Exp Neg Mul Norm Sq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/IntegrableNormPowMulExpNegMulNormSq.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory
def monomialOfMultiindex {g : ℕ} (α : Fin g →₀ ℕ) (z : EuclideanSpace ℂ (Fin g)) : ℂ :=
  ∏ i ∈ α.support, z i ^ α i
noncomputable def coordinateRotation {g : ℕ} (j : Fin g) (u : Circle) :
    EuclideanSpace ℂ (Fin g) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin g) :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun i => if i = j then rotation u else LinearIsometryEquiv.refl ℝ ℂ)
end ReciprocityTheory.ChartRestriction.G.I2


