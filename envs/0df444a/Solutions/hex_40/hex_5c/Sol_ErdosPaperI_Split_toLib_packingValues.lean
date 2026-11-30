-- Prove2me | solution 1 for ErdosPaperI.Split.toLib_packingValues
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:01:57.192613+00:00
-- url     : https://prove2.me/submissions/6ec40ba7-5ec0-4c6d-9cf7-37344a8697c9

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ff.hex_5d.Def_ErdosPaperI_StrongDuality
public import Definitions.hex_f4.hex_c6.Def_ErdosPaperI_Solution
public import Theorems.hex_e8.hex_88.Thm_ErdosPaperI_Split_toLib_feasiblePacking
public import Theorems.hex_fc.hex_db.Thm_ErdosPaperI_FiniteLP_toE_apply
attribute [local simp] ErdosPaperI.FiniteLP.toE_apply



set_option autoImplicit true
@[expose] public section
public section
open ErdosPaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
namespace ErdosPaperI
namespace Split
theorem _root_.solution (G : Split) : G.toLib.packingValues = G.packingValues := by
  ext s
  unfold PaperI.Split.packingValues Split.packingValues
  simp only [Set.mem_ofPred_eq]
  exact exists_congr fun w => and_congr (G.toLib_feasiblePacking w) Iff.rfl
end Split
end ErdosPaperI
