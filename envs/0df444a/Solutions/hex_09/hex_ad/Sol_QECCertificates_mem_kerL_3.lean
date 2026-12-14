-- Prove2me | solution 3 for QECCertificates.mem_kerL
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:26:32.619386+00:00
-- url     : https://prove2.me/submissions/0b25c561-d87f-4086-8f66-5ca658ca41e7

module
public import Definitions.hex_16.hex_ed.Def_LeanPool_QECCertificates_GF2_RowReduce
public import Definitions.hex_d7.hex_d1.Def_LeanPool_QECCertificates_GF2_KernelBasis
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {n : ℕ}
theorem solution {L : List (Vec n)} {x : Vec n} :
    x ∈ kerL L ↔ ∀ r ∈ L, r ⬝ᵥ x = 0 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold kerL; first | tauto | simp_all | grind | aesop)
