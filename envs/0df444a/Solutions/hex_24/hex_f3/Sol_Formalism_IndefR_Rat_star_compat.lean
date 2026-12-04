-- Prove2me | solution 1 for Formalism.IndefR.Rat.star_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:48:25.180571+00:00
-- url     : https://prove2.me/submissions/e7ea0ef5-4795-4eeb-88c6-9e163c42f76c

import Mathlib
import Definitions.hex_5c.hex_e1.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_RatZOfTests
import Definitions.hex_55.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_CoordRat
import Definitions.hex_75.hex_d0.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_RangeAdjointRat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Rat
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.IndefR.Cx.CxData
namespace Formalism.IndefR.Rat
theorem _root_.solution {K : Type} [Field K] [StarRing K] (σ : K →+* ℂ) {F : Type} [AddCommGroup F] [Module K F]
    {FC : Type} [NormedAddCommGroup FC] [InnerProductSpace ℂ FC] (jR : F →ₛₗ[σ] FC) (h : F →ₗ⋆[K] F →ₗ[K] K)
    (hiso : ∀ x y, ⟪jR x, jR y⟫_ℂ = σ (h x y)) (x : F) (hx : jR x ≠ 0) (a : K) :
    σ (star a) = starRingEnd ℂ (σ a) := by
  have h1 := hiso (a • x) x
  have h2 := hiso x x
  rw [LinearMap.map_smulₛₗ, inner_smul_left, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, map_mul,
    ← h2] at h1
  have hne : ⟪jR x, jR x⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hx
  have h3 := mul_right_cancel₀ hne h1
  rw [h3]
  rfl
end Formalism.IndefR.Rat
