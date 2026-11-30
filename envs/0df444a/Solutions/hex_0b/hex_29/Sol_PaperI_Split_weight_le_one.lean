-- Prove2me | solution 1 for PaperI.Split.weight_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:52:16.798368+00:00
-- url     : https://prove2.me/submissions/d1299c45-3112-4824-a60d-43fb2c3b3158

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_ec.hex_f3.Thm_PaperI_Split_triangle_has_edge

set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
open PaperI.Split
variable (G : Split)
namespace PaperI.Split
theorem _root_.solution {w : Triangle G → ℝ} (hw : FeasiblePacking G w) (T : Triangle G) :
    w T ≤ 1 := by
  obtain ⟨e, he⟩ := triangle_has_edge G T
  have hmem : T ∈ Finset.univ.filter (fun T => edgeMem G e T) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
  have hle : w T ≤ ∑ T' ∈ Finset.univ.filter (fun T => edgeMem G e T), w T' :=
    Finset.single_le_sum (fun i _ => hw.1 i) hmem
  exact le_trans hle (hw.2 e)
end PaperI.Split
