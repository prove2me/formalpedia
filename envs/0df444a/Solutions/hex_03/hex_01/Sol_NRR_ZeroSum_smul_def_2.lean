-- Prove2me | solution 2 for NRR.ZeroSum.smul_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:51:49.694395+00:00
-- url     : https://prove2.me/submissions/5e1ce9b3-e2d5-49c2-aac1-19fd17b31d7f

import Mathlib
import Definitions.hex_c9.hex_57.Def_NRR_Representation_ZeroSum
set_option autoImplicit true
open NRR
variable {n : ℕ}
theorem solution (σ : Equiv.Perm (Fin n)) (v : ZeroSum n) :
    σ • v = ZeroSum.relabel σ v := by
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
  | (try unfold ZeroSum.relabel; first | rfl | simp_all | ring | omega | grind | aesop)
