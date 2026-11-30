-- Prove2me | solution 1 for RamanujanNested.truncRadicalN_converges
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:02:27.672295+00:00
-- url     : https://prove2.me/submissions/93772a9a-1e73-4aec-b6e4-d952e5b49d94

module
public import Definitions.hex_20.hex_47.Def_RamanujanNested_Defs
public import Mathlib
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Theorems.hex_96.hex_8b.Thm_RamanujanNested_rollUpN_bounded
public import Theorems.hex_d7.hex_db.Thm_RamanujanNested_exists_ceiling_rpow
public import Theorems.hex_91.hex_c8.Thm_RamanujanNested_truncRadicalN_monotone

set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology
namespace RamanujanNested
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) {A : ℝ} (hA : 0 ≤ A)
    (a : ℕ → ℝ) (ha_nonneg : ∀ k, 0 ≤ a k) (ha_le : ∀ k, a k ≤ A) :
    ∃ L : ℝ, Tendsto (fun N => rollUpN n a 1 N) atTop (𝓝 L) := by
  obtain ⟨r, _, hr1, hceil⟩ := exists_ceiling_rpow hn hA
  have hmono : Monotone (fun N => rollUpN n a 1 N) := truncRadicalN_monotone n a ha_nonneg
  have hbdd : BddAbove (Set.range (fun N => rollUpN n a 1 N)) := by
    refine ⟨r, ?_⟩
    rintro x ⟨N, rfl⟩
    exact (rollUpN_bounded hA hceil N 1 a (by norm_num) hr1 ha_nonneg ha_le).2
  exact ⟨⨆ i, rollUpN n a 1 i, tendsto_atTop_ciSup hmono hbdd⟩
end RamanujanNested
