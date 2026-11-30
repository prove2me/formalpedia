-- Prove2me | solution 1 for GlobalTheory.ResidueCover.exists_integral_multiple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:38:51.082102+00:00
-- url     : https://prove2.me/submissions/c8b7f97a-30a0-4455-888e-aabee834ba7a

import Mathlib
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_1b.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteNormalCoverResiduePoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ResidueCover
namespace GlobalTheory.ResidueCover
theorem _root_.solution (A κ K : Type) [CommRing A] [Field κ] [Field K] [Algebra A κ]
    [Algebra κ K] [Algebra A K] [IsScalarTower A κ K] [Algebra.IsAlgebraic κ K]
    (h : ∀ z : κ, ∃ a b : A, z = algebraMap A κ a / algebraMap A κ b) (k : K) :
    ∃ y : A, algebraMap A K y ≠ 0 ∧ IsIntegral A (y • k) := by
  let B : Subalgebra A κ := ⊥
  haveI : IsFractionRing B κ := IsFractionRing.of_field B κ fun z => by
    obtain ⟨a, b, rfl⟩ := h z
    exact ⟨algebraMap A B a, algebraMap A B b, rfl⟩
  have hs : Function.Surjective (algebraMap A B) := by
    rintro ⟨_, a, rfl⟩
    exact ⟨a, rfl⟩
  haveI : Algebra.IsIntegral A B := Algebra.isIntegral_of_surjective hs
  have halg : IsAlgebraic B k :=
    (IsFractionRing.isAlgebraic_iff B κ K).mpr (Algebra.IsAlgebraic.isAlgebraic k)
  obtain ⟨y, hy0, hc⟩ := halg.exists_integral_multiple
  obtain ⟨a, rfl⟩ := hs y
  refine ⟨a, fun h0 => hy0 ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply A κ K, map_eq_zero] at h0
    exact Subtype.ext h0
  · rw [algebraMap_smul] at hc
    exact isIntegral_trans _ hc
end GlobalTheory.ResidueCover
