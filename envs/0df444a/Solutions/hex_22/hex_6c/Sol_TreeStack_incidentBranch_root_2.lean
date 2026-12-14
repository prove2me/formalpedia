-- Prove2me | solution 2 for TreeStack.incidentBranch_root
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:18:38.814264+00:00
-- url     : https://prove2.me/submissions/34aea520-7245-4619-b726-f516750f4bc2

import Mathlib
import Definitions.hex_08.hex_57.Def_TreeStack_Boundary
import Definitions.hex_4e.hex_a5.Def_TreeStack_RootScore
set_option autoImplicit false
open TreeStack
open scoped BigOperators Classical
variable {V : Type*} [Fintype V] {T : FiniteTree V}
theorem solution (r u : V) (h : T.graph.Adj u r) :
    (incidentBranch T r u h).root = u := by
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
  | (try unfold incidentBranch; try unfold root; first | rfl | ring | abel | norm_num | simp_all | grind)
