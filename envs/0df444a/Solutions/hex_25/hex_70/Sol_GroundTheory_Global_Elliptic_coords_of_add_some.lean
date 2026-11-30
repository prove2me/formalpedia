-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.coords_of_add_some
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:42:22.960131+00:00
-- url     : https://prove2.me/submissions/4d7826ae-2e57-4b3d-8e9f-8184142e47d4

import Mathlib
import Definitions.hex_e0.hex_0d.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicGerm
import Definitions.hex_71.hex_5e.Def_GroundTheory_GlobalFields_ComplexMultiplication_UniformizationGroup
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
import Definitions.hex_d9.hex_bb.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicPoints

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {W : WeierstrassCurve ℂ}
namespace GroundTheory.Global.Elliptic
theorem _root_.solution {x₁ y₁ x₂ y₂ x₃ y₃ : ℂ} {k₁ : W.toAffine.Nonsingular x₁ y₁}
    {k₂ : W.toAffine.Nonsingular x₂ y₂} {k₃ : W.toAffine.Nonsingular x₃ y₃} (hx : x₁ ≠ x₂)
    (h : Point.some x₁ y₁ k₁ + Point.some x₂ y₂ k₂ = Point.some x₃ y₃ k₃) :
    x₃ = W.toAffine.addX x₁ x₂ ((y₁ - y₂) / (x₁ - x₂)) ∧
      y₃ = W.toAffine.addY x₁ x₂ y₁ ((y₁ - y₂) / (x₁ - x₂)) := by
  rw [Point.add_some (fun h ↦ hx h.1), Point.some.injEq, slope_of_X_ne hx] at h
  exact ⟨h.1.symm, h.2.symm⟩
end GroundTheory.Global.Elliptic
