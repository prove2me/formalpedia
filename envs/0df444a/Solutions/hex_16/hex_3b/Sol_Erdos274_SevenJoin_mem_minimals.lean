-- Prove2me | solution 1 for Erdos274.SevenJoin.mem_minimals
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:59:46.178385+00:00
-- url     : https://prove2.me/submissions/c7f98108-0efe-4ddf-83d5-c90e3a7b53ce

module
public import Definitions.hex_93.hex_97.Def_Erdos274_KnownCases_Solvable_SevenInstance
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_36.hex_4d.Def_Erdos274_KnownCases_Solvable_SevenJoin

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
theorem _root_.solution {S : Finset (ι → ℕ)} {x : ι → ℕ} :
    x ∈ minimals S ↔ x ∈ S ∧ ∀ y ∈ S, y ≤ x → y = x := by
  classical
  rw [minimals, Finset.mem_filter]
end Erdos274.SevenJoin
