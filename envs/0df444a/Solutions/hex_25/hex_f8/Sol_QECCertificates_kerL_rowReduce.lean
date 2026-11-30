-- Prove2me | solution 1 for QECCertificates.kerL_rowReduce
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T12:06:31.545249+00:00
-- url     : https://prove2.me/submissions/c21eccf0-bb78-4854-bb28-c89decd8ea00

module
public import Definitions.hex_16.hex_ed.Def_LeanPool_QECCertificates_GF2_RowReduce
public import Definitions.hex_d7.hex_d1.Def_LeanPool_QECCertificates_GF2_KernelBasis
public import Theorems.hex_12.hex_60.Thm_QECCertificates_kerL_eq_of_spanL_eq
public import Theorems.hex_ec.hex_c4.Thm_QECCertificates_kerVec_mem_kerL
public import Theorems.hex_77.hex_98.Thm_QECCertificates_mem_kerBasis
public import Theorems.hex_4d.hex_b1.Thm_QECCertificates_kerL_le_spanL_kerBasis
public import Theorems.hex_5d.hex_f7.Thm_QECCertificates_isReduced_rowReduce
public import Theorems.hex_54.hex_8d.Thm_QECCertificates_spanL_rowReduce


set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {n : ℕ}
namespace QECCertificates
theorem _root_.solution (L : List (Vec n)) :
    kerL L = spanL (kerBasis (rowReduce L)) := by
  rw [← kerL_eq_of_spanL_eq (spanL_rowReduce L)]
  refine le_antisymm (kerL_le_spanL_kerBasis (isReduced_rowReduce L)) ?_
  refine Submodule.span_le.2 fun x hx => ?_
  have hx' : x ∈ kerBasis (rowReduce L) := hx
  rw [mem_kerBasis] at hx'
  obtain ⟨j, -, rfl⟩ := hx'
  exact kerVec_mem_kerL (isReduced_rowReduce L) j
end QECCertificates
