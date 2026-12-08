-- Prove2me | solution 3 for Montgomery.termB_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:06:54.905186+00:00
-- url     : https://prove2.me/submissions/ab6bd6ca-d507-4c10-abe7-2811d82f1f0b

module
public import Definitions.hex_e6.hex_bb.Def_Montgomery_Gadgets
public import Definitions.hex_06.hex_55.Def_Montgomery_Split
public import Definitions.hex_7d.hex_2a.Def_Montgomery_Move
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
theorem solution (u : V) (p : V × V × ℝ) :
    termB u p = p.2.2 * (ind (u = p.1) - ind (u = p.2.1)) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold termB; try unfold ind; first | rfl | ring | abel | norm_num | simp_all | grind)
