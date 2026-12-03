-- Prove2me | Definitions.hex_ee.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_EventuallyDifferentiableAt
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_EventuallyDifferentiableAt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T01:14:15.966374+00:00
-- url     : https://prove2.me/theorems/eecc59e9-44b7-4272-8bc1-e8c024946345
-- title:
--   Eventually Differentiable At
-- statement:
--   Definitions and structural lemmas for Eventually Differentiable At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/EventuallyDifferentiableAt.lean

import Mathlib
import Definitions.hex_17.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_ExistsFormOfMemChartRingZ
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace SectionNormSqExtension
section Poly
variable {J : Type} [Fintype J]
end Poly
section Levi
variable {J : Type} [Fintype J]
def IsFlat (u : (J → ℂ) → ℝ) (z w : J → ℂ) : Prop :=
  ContDiffAt ℝ 2 u z ∧ u z = 0 ∧ fderiv ℝ u z w = 0 ∧ fderiv ℝ u z (Complex.I • w) = 0 ∧ leviForm u z w = 0
end Levi
section Graph
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable (ι) in

def oldEmb (N : ℕ) (p : Σ k, ι k) : Σ k, addIdx ι N k := ⟨some p.1, p.2⟩
variable (ι) in

def oldL (N : ℕ) : ((Σ k, addIdx ι N k) → ℂ) →L[ℂ] ((Σ k, ι k) → ℂ) :=
  ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : (Σ k, addIdx ι N k) => ℂ)
    (oldEmb ι N p)
variable (ι) in

def newL (N : ℕ) : ((Σ k, addIdx ι N k) → ℂ) →L[ℂ] (Fin N → ℂ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : (Σ k, addIdx ι N k) => ℂ)
    (⟨none, j⟩ : Σ k, addIdx ι N k)
end Graph
end SectionNormSqExtension
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


