-- Prove2me | solution 4 for ULHC.MP.isPath_singleton
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:02:20.328721+00:00
-- url     : https://prove2.me/submissions/8716ec10-00ce-49ef-863f-751da240382e

import Mathlib
import Definitions.hex_52.hex_c9.Def_ULHC_MinPath
set_option autoImplicit true
open ULHC ULHC.MP
variable {α : Type}
variable {src mid tgt : α → Bool} {edge : α → α → Bool} {w : α → ℕ}
theorem solution {x : α} :
    IsPath src mid tgt edge [x] ↔ src x = true ∧ tgt x = true := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold IsPath; try unfold src; try unfold mid; first | rfl | simp_all | ring | omega | grind | aesop)
