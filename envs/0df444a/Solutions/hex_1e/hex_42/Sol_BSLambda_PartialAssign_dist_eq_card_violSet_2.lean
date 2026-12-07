-- Prove2me | solution 2 for BSLambda.PartialAssign.dist_eq_card_violSet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:50.236584+00:00
-- url     : https://prove2.me/submissions/b93fd366-06ab-4def-8d44-dab399ba1190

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
