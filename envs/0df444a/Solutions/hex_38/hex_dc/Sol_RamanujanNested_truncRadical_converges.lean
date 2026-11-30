-- Prove2me | solution 1 for RamanujanNested.truncRadical_converges
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:59:51.663342+00:00
-- url     : https://prove2.me/submissions/d386f05d-788f-45f8-9d3b-a55c94e7c587

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Mathlib
public import Definitions.hex_a7.hex_ad.Def_RamanujanNested_Convergence
public import Theorems.hex_d3.hex_46.Thm_RamanujanNested_truncRadical_bounded
public import Theorems.hex_b9.hex_5d.Thm_RamanujanNested_truncRadical_monotone


set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology
namespace RamanujanNested
theorem _root_.solution {A : ℝ} (hA : 0 ≤ A) (a : ℕ → ℝ)
    (ha_nonneg : ∀ k, 0 ≤ a k) (ha_le : ∀ k, a k ≤ A) :
    ∃ L : ℝ, Tendsto (truncRadical a) atTop (𝓝 L) := by
  have hmono : Monotone (truncRadical a) := truncRadical_monotone a ha_nonneg
  have hbdd : BddAbove (Set.range (truncRadical a)) := by
    refine ⟨rStar A, ?_⟩
    rintro x ⟨N, rfl⟩
    exact (truncRadical_bounded hA N a ha_le).2
  exact ⟨⨆ i, truncRadical a i, tendsto_atTop_ciSup hmono hbdd⟩
end RamanujanNested
