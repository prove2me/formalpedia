-- Prove2me | solution 3 for BSLambda.PartialAssign.dist_eq_card_violSet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:32:11.022637+00:00
-- url     : https://prove2.me/submissions/82884cd7-9945-4d8d-b02e-dba2f19a2f53

module
public import Definitions.hex_82.hex_8b.Def_LeanPool_BlockSpectralSensitivity_Defs_Cube
public import Definitions.hex_fc.hex_b9.Def_LeanPool_BlockSpectralSensitivity_Defs_Subcube
set_option autoImplicit true
@[expose] public section
public section
open BSLambda
open BSLambda.PartialAssign
variable {V : Type*}
variable [Fintype V]
theorem solution (P : PartialAssign V) (x : Input V) :
    P.dist x = (P.violSet x).card := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold P.dist; try unfold P.violSet; try unfold card; first | rfl | omega | ring | norm_num | simp_all | grind)
