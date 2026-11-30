-- Prove2me | Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
-- name    : GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T08:49:59.442342+00:00
-- url     : https://prove2.me/theorems/eafb6144-140f-54cd-819e-242c87dcc0dc
-- title:
--   PDual Stacked Exc Geo First
-- statement:
--   Definitions and structural lemmas for PDual Stacked Exc Geo First, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean

import Mathlib
import Definitions.hex_d2.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
  Matrix
noncomputable section
namespace StackedExceptionalFirstGeometric
variable {K : Type} [Field K] [NumberField K] {i : ℕ}
variable {T : Type} [Fintype T] [DecidableEq T]
def formCoord : (Fin i → K) →+ ProjField K i :=
  AddMonoidHom.mk' (fun v => algebraMap (MvPolynomial (Fin i) K) (ProjField K i) (∑ j, C (v j) * X j))
    (by intro v w; simp [add_mul, Finset.sum_add_distrib])
def IsLinAt {F' : HermLattice K i} (b' : Module.Basis T ℤ (dualLattice F')) (f : MRing (dualBlocks T))
    (v : Fin i → K) : Prop :=
  mConeMap (dualLatticeCoord b') f = C (formCoord v) * X ()
def linD (m : T → ℤ) : MRing (dualBlocks T) := ∑ s, C (m s) * X ⟨(), s⟩
def fstEmb : MRing (dualBlocks T) →ₐ[ℤ] MRing (stackedBlocks T) :=
  rename fun p : (Σ _ : Unit, T) => (⟨Sum.inl (), p.2⟩ : Σ k, stackedBlocks T k)
end StackedExceptionalFirstGeometric
end
end GroundTheory.Heights₂.Heights


