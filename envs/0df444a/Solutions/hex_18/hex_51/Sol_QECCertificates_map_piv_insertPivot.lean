-- Prove2me | solution 1 for QECCertificates.map_piv_insertPivot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T12:03:33.190703+00:00
-- url     : https://prove2.me/submissions/b77eda30-9ae5-4132-80b7-08cb50c6d114

module
public import Definitions.hex_d7.hex_d1.Def_LeanPool_QECCertificates_GF2_KernelBasis
public import Definitions.hex_17.hex_a1.Def_LeanPool_QECCertificates_GF2_RankCertificate
public import Theorems.hex_13.hex_63.Thm_QECCertificates_addSmul_apply
public import Theorems.hex_eb.hex_9b.Thm_QECCertificates_add_self
public import Theorems.hex_09.hex_ad.Thm_QECCertificates_mem_kerL
public import Theorems.hex_43.hex_7a.Thm_QECCertificates_mem_support
public import Theorems.hex_98.hex_d0.Thm_QECCertificates_rowReduceFrom_cons
public import Theorems.hex_c2.hex_c3.Thm_QECCertificates_rowReduceFrom_nil
attribute [local simp] QECCertificates.addSmul_apply
attribute [local simp] QECCertificates.add_self
attribute [local simp] QECCertificates.mem_kerL
attribute [local simp] QECCertificates.mem_support
attribute [local simp] QECCertificates.rowReduceFrom_cons
attribute [local simp] QECCertificates.rowReduceFrom_nil



set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
open _root_.Matrix
variable {n : ℕ}
namespace QECCertificates
theorem _root_.solution (D : List (PivRow n)) (w : Vec n) (p : Fin n) :
    (insertPivot D w p).map (·.2) = (D.map (·.2)) ++ [p] := by
  simp [insertPivot, List.map_map, Function.comp_def]
end QECCertificates
