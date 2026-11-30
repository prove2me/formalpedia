-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ToricBasis.exists_isCompl_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:40:40.323369+00:00
-- url     : https://prove2.me/submissions/8f6df66f-a635-4d77-9b82-604dd106d345

import Mathlib
import Definitions.hex_45.hex_85.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsAdaptedUnimodular

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped BigOperators ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ToricBasis
namespace GlobalTheory.CompanionTheory.ToricBasis
theorem _root_.solution {g : ℕ} (f : (Fin g → ℤ) →ₗ[ℤ] (Fin g → ℤ)) :
    ∃ M : Submodule ℤ (Fin g → ℤ), IsCompl M (LinearMap.ker f) := by
  haveI : Module.Free ℤ (LinearMap.range f) := Module.free_of_finite_type_torsion_free'
  obtain ⟨t, ht⟩ :=
    LinearMap.exists_rightInverse_of_surjective f.rangeRestrict (LinearMap.range_rangeRestrict f)
  have hft : ∀ y : LinearMap.range f, f (t y) = y := fun y =>
    congrArg Subtype.val (LinearMap.congr_fun ht y)
  refine ⟨LinearMap.range t, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro x ⟨y, rfl⟩ hy
    rw [LinearMap.mem_ker] at hy
    have hy0 : y = 0 := Subtype.ext ((hft y).symm.trans hy)
    rw [hy0, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    rw [Submodule.mem_sup]
    refine ⟨t (f.rangeRestrict x), LinearMap.mem_range_self _ _, x - t (f.rangeRestrict x), ?_,
      by abel⟩
    rw [LinearMap.mem_ker, map_sub, hft, sub_eq_zero]
    rfl
end GlobalTheory.CompanionTheory.ToricBasis
