-- Prove2me | solution 2 for CCS.resid_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:24:40.444946+00:00
-- url     : https://prove2.me/submissions/fe0a9880-87cb-4b2b-b949-04b3ad7acdc5

import Mathlib
import Definitions.hex_97.hex_67.Def_EventStructures_LTS_Basic
import Definitions.hex_b1.hex_cd.Def_EventStructures_CCS_Semantics
import Definitions.hex_c1.hex_8d.Def_EventStructures_CCS_Bisimulation
set_option autoImplicit true
open CCS ConfFamily
open CCS
universe u
variable {Name : Type u}
theorem solution (c : Set (semantics (.nil : Process Name)).Event) :
    resid .nil c = .nil := by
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
  | (try unfold resid; try unfold nil; first | rfl | simp_all | ring | omega | grind | aesop)
