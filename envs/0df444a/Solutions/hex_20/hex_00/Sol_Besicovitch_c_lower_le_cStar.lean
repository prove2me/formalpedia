-- Prove2me | solution 1 for Besicovitch.c_lower_le_cStar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:58:00.548367+00:00
-- url     : https://prove2.me/submissions/d62fb541-5d0f-4849-a3bb-8aa2837643ac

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
theorem _root_.solution (h : ∃ c B : ℝ, IsEndpointPair c B) :
    13866128436518096 / 10 ^ 16 ≤ cStar := by
  rw [cStar]
  apply le_csInf
  · rcases h with ⟨c, B, h⟩
    exact ⟨c, B, h⟩
  · rintro c ⟨B, h⟩
    exact h.c_mem_isolation_box.1.le
end Besicovitch
