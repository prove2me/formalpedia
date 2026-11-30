-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_mem_dualIdeal_of_isLinAt_quad_ae3b2d1fb0be
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:59:41.588593+00:00
-- url     : https://prove2.me/submissions/1a8cade2-0560-4f2a-820d-17ebb122976c

import Mathlib
import Definitions.hex_d2.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExc
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
  Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
variable {K : Type} [Field K] [NumberField K] {i : ℕ}
variable {T : Type} [Fintype T] [DecidableEq T]
namespace GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
theorem _root_.solution {F' : HermLattice K i} {b' : Module.Basis T ℤ (dualLattice F')}
    {f₁ f₂ f₃ f₄ : MRing (dualBlocks T)} {v₁ v₂ v₃ v₄ : Fin i → K} (h₁ : IsLinAt b' f₁ v₁) (h₂ : IsLinAt b' f₂ v₂)
    (h₃ : IsLinAt b' f₃ v₃) (h₄ : IsLinAt b' f₄ v₄)
    (hq : formCoord v₁ * formCoord v₂ = formCoord v₃ * formCoord v₄) :
    f₁ * f₂ - f₃ * f₄ ∈ dualIdeal b' := by
  show _ ∈ RingHom.ker (mConeMap (dualLatticeCoord b'))
  rw [RingHom.mem_ker, map_sub, map_mul, map_mul, h₁, h₂, h₃, h₄]
  have : (C (formCoord v₁) * C (formCoord v₂) : MvPolynomial Unit (ProjField K i)) =
      C (formCoord v₃) * C (formCoord v₄) := by rw [← C_mul, ← C_mul, hq]
  linear_combination (X () * X () : MvPolynomial Unit (ProjField K i)) * this
end GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
