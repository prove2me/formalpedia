-- Prove2me | solution 1 for PaperI.Sanity.fracPackingNumber_eq_zero_of_cliqueFinset_eq_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:06:42.71629+00:00
-- url     : https://prove2.me/submissions/07ab6a78-afe2-4833-9d83-107e6dd028f7

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
public import Theorems.hex_fc.hex_db.Thm_ErdosPaperI_FiniteLP_toE_apply
public import Theorems.hex_7e.hex_a1.Thm_PaperI_isFracTrianglePacking_zero
public import Theorems.hex_4d.hex_5a.Thm_PaperI_le_fracPackingNumber
attribute [local simp] ErdosPaperI.FiniteLP.toE_apply



set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset
namespace PaperI.Sanity
theorem _root_.solution {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.cliqueFinset 3 = ∅) :
    fracPackingNumber G = 0 := by
  apply le_antisymm
  · refine csSup_le ⟨0, fun _ => 0, isFracTrianglePacking_zero G, by simp⟩ ?_
    rintro _ ⟨w, -, rfl⟩
    simp [h]
  · simpa [h] using le_fracPackingNumber G (isFracTrianglePacking_zero G)
end PaperI.Sanity
