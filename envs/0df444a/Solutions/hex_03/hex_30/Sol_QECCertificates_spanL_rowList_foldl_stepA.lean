-- Prove2me | solution 1 for QECCertificates.spanL_rowList_foldl_stepA
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T12:12:27.494065+00:00
-- url     : https://prove2.me/submissions/c8f501a4-8b2a-4f2e-8dd3-fa09f0a5917c

module
public import Definitions.hex_17.hex_a1.Def_LeanPool_QECCertificates_GF2_RankCertificate
public import Definitions.hex_26.hex_56.Def_LeanPool_QECCertificates_GF2_RankEchelon
public import Theorems.hex_c9.hex_f2.Thm_QECCertificates_spanL_rowList_stepA
public import Theorems.hex_13.hex_63.Thm_QECCertificates_addSmul_apply
public import Theorems.hex_eb.hex_9b.Thm_QECCertificates_add_self
public import Theorems.hex_09.hex_ad.Thm_QECCertificates_mem_kerL
public import Theorems.hex_43.hex_7a.Thm_QECCertificates_mem_support
public import Theorems.hex_98.hex_d0.Thm_QECCertificates_rowReduceFrom_cons
public import Theorems.hex_c2.hex_c3.Thm_QECCertificates_rowReduceFrom_nil
public import Theorems.hex_74.hex_a2.Thm_QECCertificates_spanL_append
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
variable {n : ℕ}
namespace QECCertificates
theorem _root_.solution (D : List (PivRow n)) (L : List (Vec n)) :
    spanL (rowList (L.foldl stepA D)) = spanL (rowList D ++ L) := by
  induction L generalizing D with
  | nil => simp
  | cons v rest ih =>
      rw [List.foldl_cons, ih (stepA D v)]
      calc spanL (rowList (stepA D v) ++ rest)
          = spanL (rowList (stepA D v)) ⊔ spanL rest := spanL_append _ _
        _ = spanL (rowList D ++ [v]) ⊔ spanL rest := by rw [spanL_rowList_stepA]
        _ = (spanL (rowList D) ⊔ spanL [v]) ⊔ spanL rest := by rw [spanL_append]
        _ = spanL (rowList D) ⊔ (spanL [v] ⊔ spanL rest) := sup_assoc _ _ _
        _ = spanL (rowList D) ⊔ spanL ([v] ++ rest) := by rw [spanL_append]
        _ = spanL (rowList D ++ (v :: rest)) := (spanL_append _ _).symm
end QECCertificates
