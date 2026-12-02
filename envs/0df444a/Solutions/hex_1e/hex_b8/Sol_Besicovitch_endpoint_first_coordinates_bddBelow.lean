-- Prove2me | solution 1 for Besicovitch.endpoint_first_coordinates_bddBelow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:56:25.926286+00:00
-- url     : https://prove2.me/submissions/d554cc20-07b4-4edc-a2be-933e8adb34a7

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
public import Theorems.hex_d3.hex_2f.Thm_Besicovitch_IsEndpointPair_c_mem_isolation_box

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution :
    BddBelow {c : ℝ | ∃ B : ℝ, IsEndpointPair c B} := by
  refine ⟨13866128436518096 / 10 ^ 16, ?_⟩
  rintro c ⟨B, h⟩
  exact h.c_mem_isolation_box.1.le
end Besicovitch
