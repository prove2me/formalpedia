-- Prove2me | solution 2 for P010.orderedPrimeClass_head
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:32:13.650806+00:00
-- url     : https://prove2.me/submissions/bedb5427-8974-4093-a528-0bb3cd374ed2

module
public import Definitions.hex_30.hex_1a.Def_CoprimeAdjacencies_Statement
public import Definitions.hex_88.hex_b5.Def_CoprimeAdjacencies_CompatMaxPrimeFac
public import Definitions.hex_9e.hex_f6.Def_CoprimeAdjacencies_Proof
set_option autoImplicit true
@[expose] public section
public section
open P010
theorem solution (n p u v : ℕ) :
    (orderedPrimeClass n p u v).head? = some u := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
