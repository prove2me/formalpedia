-- Prove2me | solution 1 for Besicovitch.IsEndpointPair.radicands_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:58:14.555172+00:00
-- url     : https://prove2.me/submissions/01227607-0209-4b67-9945-6da90dfee9ef

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
public import Theorems.hex_d3.hex_2f.Thm_Besicovitch_IsEndpointPair_c_mem_isolation_box
public import Theorems.hex_81.hex_ea.Thm_Besicovitch_IsEndpointPair_second_mem_isolation_box

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
namespace IsEndpointPair
theorem _root_.solution {c B : ℝ} (h : IsEndpointPair c B) :
    0 < (B ^ 2 - 1) / 2 ∧
      0 < (B ^ 2 + (4 * c ^ 2 - 2 * c - B) ^ 2) / 2 - c ^ 2 := by
  have hcl := h.c_mem_isolation_box.1
  have hcu := h.c_mem_isolation_box.2
  have hBl := h.second_mem_isolation_box.1
  have hc0 : 0 < c := by
    norm_num at hcl ⊢
    linarith
  have hc : c < 7 / 5 := by
    norm_num at hcu ⊢
    linarith
  have hB : 14 / 5 < B := by
    norm_num at hBl ⊢
    linarith
  have hc_sq : c ^ 2 < (7 / 5 : ℝ) ^ 2 := by
    nlinarith
  have hB_sq : (14 / 5 : ℝ) ^ 2 < B ^ 2 := by
    nlinarith
  constructor
  · nlinarith
  · nlinarith [sq_nonneg (4 * c ^ 2 - 2 * c - B)]
end IsEndpointPair
end Besicovitch
