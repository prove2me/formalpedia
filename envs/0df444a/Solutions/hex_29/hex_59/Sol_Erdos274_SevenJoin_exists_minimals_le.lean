-- Prove2me | solution 1 for Erdos274.SevenJoin.exists_minimals_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:11:00.486927+00:00
-- url     : https://prove2.me/submissions/acb2ca07-41c3-443c-817f-c1a6f0ba209c

module
public import Definitions.hex_93.hex_97.Def_Erdos274_KnownCases_Solvable_SevenInstance
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_36.hex_4d.Def_Erdos274_KnownCases_Solvable_SevenJoin
public import Theorems.hex_16.hex_3b.Thm_Erdos274_SevenJoin_mem_minimals

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenJoin
open Set QuotientShadow ExpWeight ApexCharging DivisorWeight
open scoped ENNReal NNReal Pointwise
universe u v
variable {ι : Type*}
namespace Erdos274.SevenJoin
theorem _root_.solution {S : Finset (ι → ℕ)} {x : ι → ℕ} (hx : x ∈ S) :
    ∃ m ∈ minimals S, m ≤ x := by
  obtain ⟨b, hbx, hb⟩ := (S.finite_toSet.isPWO).exists_le_minimal (Finset.mem_coe.mpr hx)
  exact ⟨b, mem_minimals.mpr ⟨hb.1, fun y hy hyb ↦ le_antisymm hyb (hb.2 hy hyb)⟩, hbx⟩
end Erdos274.SevenJoin
