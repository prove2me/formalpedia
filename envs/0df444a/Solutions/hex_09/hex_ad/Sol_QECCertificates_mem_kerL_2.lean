-- Prove2me | solution 2 for QECCertificates.mem_kerL
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:38:38.745921+00:00
-- url     : https://prove2.me/submissions/0c8171f0-ef3f-4010-a838-1b59f0ca7773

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
  exact Iff.rfl
