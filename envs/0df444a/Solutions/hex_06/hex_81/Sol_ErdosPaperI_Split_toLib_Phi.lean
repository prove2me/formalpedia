-- Prove2me | solution 1 for ErdosPaperI.Split.toLib_Phi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:02:53.21254+00:00
-- url     : https://prove2.me/submissions/64736b9b-2e97-4e47-9bd1-162c47ca2599

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ff.hex_5d.Def_ErdosPaperI_StrongDuality
public import Definitions.hex_f4.hex_c6.Def_ErdosPaperI_Solution
public import Theorems.hex_40.hex_5c.Thm_ErdosPaperI_Split_toLib_packingValues

set_option autoImplicit true
@[expose] public section
public section
open ErdosPaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
namespace ErdosPaperI
namespace Split
theorem _root_.solution (G : Split) : G.toLib.Phi = G.Phi := by
  have h1 : G.toLib.edgeCount = G.edgeCount := rfl
  unfold PaperI.Split.Phi Split.Phi PaperI.Split.nu3star Split.nu3star
  rw [h1, G.toLib_packingValues]
end Split
end ErdosPaperI
