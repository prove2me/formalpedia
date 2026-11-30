-- Prove2me | solution 1 for GlobalTheory.T.lattice_span_intersection_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:43:59.112846+00:00
-- url     : https://prove2.me/submissions/2860bdd8-cefd-4113-bb18-09140664fe10

import Mathlib
import Definitions.hex_a8.hex_90.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeSpanIntersectionBasis
import Definitions.hex_66.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigCoordApply
import Definitions.hex_d5.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeSpanIntersectionBasisStatement
import Theorems.hex_0c.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_exists_dual_integral_of_saturated_free_part


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open NumberField GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExG
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (V C : Type) [CommRing V] [IsDomain V] [ValuationRing V] [Field C] [Algebra V C] [IsFractionRing V C] (W : Type) [AddCommGroup W] [Module C W] [Module V W] [IsScalarTower V C W] [FiniteDimensional C W] (Lie : Submodule V W) (n : ℕ) (w : Fin n → W), Lie.FG → Submodule.span C (Lie : Set W) = ⊤ → LinearIndependent C w → (∀ y, y ∈ Submodule.span V (Set.range w) ↔ y ∈ Lie ∧ y ∈ Submodule.span C (Set.range w)) → ∀ j, ∃ φ : Module.Dual C W, (∀ y ∈ Lie, φ y ∈ (algebraMap V C).range) ∧ ∀ k, φ (w k) = if k = j then 1 else 0 := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Flat.exists_dual_integral_of_saturated_free_part | exact GlobalTheory.CompanionTheory.Ar.Flat.exists_dual_integral_of_saturated_free_part | (intros; apply GlobalTheory.CompanionTheory.Ar.Flat.exists_dual_integral_of_saturated_free_part <;> assumption)
end _root_.GlobalTheory.T
