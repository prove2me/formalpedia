-- Prove2me | solution 2 for ChromaticReconstruction.vx_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:07.379053+00:00
-- url     : https://prove2.me/submissions/f3e0455a-a137-4b4e-9f73-b23b26cb4909

import Mathlib
import Definitions.hex_8b.hex_a9.Def_RequestProject_Forest
import Definitions.hex_6e.hex_d6.Def_RequestProject_PathLeaf
set_option autoImplicit true
open Finset
open scoped Classical
noncomputable section
open ChromaticReconstruction
theorem solution (n x : ℕ) : (vx n x).val = min x n := by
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
  | (try unfold val; try unfold min; first | rfl | simp_all | ring | omega | grind | aesop)
