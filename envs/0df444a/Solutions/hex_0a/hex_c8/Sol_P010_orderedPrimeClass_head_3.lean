-- Prove2me | solution 3 for P010.orderedPrimeClass_head
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:31:20.397101+00:00
-- url     : https://prove2.me/submissions/5d07ab7c-2e08-408a-9197-210776f5911f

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
  | (try unfold orderedPrimeClass; try unfold some; first | rfl | omega | ring | norm_num | simp_all | grind)
