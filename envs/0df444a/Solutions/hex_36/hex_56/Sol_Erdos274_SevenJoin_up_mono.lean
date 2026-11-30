-- Prove2me | solution 1 for Erdos274.SevenJoin.up_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:28:32.158622+00:00
-- url     : https://prove2.me/submissions/61cb47c0-8b48-4aea-abb7-c6f1072a9e2a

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
theorem _root_.solution {S T : Set (ι → ℕ)} (h : S ⊆ T) : up S ⊆ up T :=
  fun _ ⟨x, hx, hz⟩ ↦ ⟨x, h hx, hz⟩
end Erdos274.SevenJoin
