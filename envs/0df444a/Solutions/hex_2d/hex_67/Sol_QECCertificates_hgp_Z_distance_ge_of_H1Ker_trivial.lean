-- Prove2me | solution 1 for QECCertificates.hgp_Z_distance_ge_of_H1Ker_trivial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T12:21:00.937244+00:00
-- url     : https://prove2.me/submissions/c9ef817d-150b-4283-8874-584a63747cf8

module
public import Definitions.hex_c2.hex_8f.Def_LeanPool_QECCertificates_GF2_HGPCleaning
public import Definitions.hex_04.hex_c5.Def_LeanPool_QECCertificates_GF2_HGPTranspose
public import Definitions.hex_e7.hex_67.Def_LeanPool_QECCertificates_GF2_HGPCleaningDual
public import Theorems.hex_13.hex_63.Thm_QECCertificates_addSmul_apply
public import Theorems.hex_eb.hex_9b.Thm_QECCertificates_add_self
public import Theorems.hex_f6.hex_ee.Thm_QECCertificates_blockL_apply
public import Theorems.hex_bf.hex_c8.Thm_QECCertificates_blockR_apply
public import Theorems.hex_0c.hex_0c.Thm_QECCertificates_hammingNorm_swapBlocks
public import Theorems.hex_9e.hex_c3.Thm_QECCertificates_hgpHZ_mulVec_eq_zero_iff_swap
public import Theorems.hex_0c.hex_8e.Thm_QECCertificates_hgp_X_distance_ge_of_adjoint_ker_trivial
public import Theorems.hex_09.hex_ad.Thm_QECCertificates_mem_kerL
public import Theorems.hex_a9.hex_eb.Thm_QECCertificates_mem_rowSpace_X_of_swap_mem_rowSpace_Z
public import Theorems.hex_43.hex_7a.Thm_QECCertificates_mem_support
public import Theorems.hex_f0.hex_3d.Thm_QECCertificates_readOff_nil
public import Theorems.hex_98.hex_d0.Thm_QECCertificates_rowReduceFrom_cons
public import Theorems.hex_c2.hex_c3.Thm_QECCertificates_rowReduceFrom_nil
attribute [local simp] QECCertificates.addSmul_apply
attribute [local simp] QECCertificates.add_self
attribute [local simp] QECCertificates.blockL_apply
attribute [local simp] QECCertificates.blockR_apply
attribute [local simp] QECCertificates.mem_kerL
attribute [local simp] QECCertificates.mem_support
attribute [local simp] QECCertificates.readOff_nil
attribute [local simp] QECCertificates.rowReduceFrom_cons
attribute [local simp] QECCertificates.rowReduceFrom_nil



set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open _root_.Matrix
open scoped BigOperators
variable {r₁ n₁ r₂ n₂ : ℕ}
namespace QECCertificates
theorem _root_.solution
    (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2)) (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    {v : (Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂) → ZMod 2}
    (hv : hgpHZ H₁ H₂ *ᵥ v = 0)
    (hlog : v ∉ (hgpHX H₁ H₂).certificateRowSpace) {d₁T : ℕ}
    (hd₁ : ∀ w : Vec r₁, w ≠ 0 → H₁.transpose *ᵥ w = 0 → d₁T ≤ hammingNorm w)
    (hT : ∀ u : Vec n₁, H₁ *ᵥ u = 0 → u = 0) :
    d₁T ≤ hammingNorm v := by
  have hmain := hgp_X_distance_ge_of_adjoint_ker_trivial (H₁ := H₁.transpose)
    (H₂ := H₂.transpose) (v := fun c => v (swapBlocks c)) (d₁ := d₁T)
    ((hgpHZ_mulVec_eq_zero_iff_swap H₁ H₂ v).mp hv)
    (fun hmem => hlog (mem_rowSpace_X_of_swap_mem_rowSpace_Z H₁ H₂ hmem))
    hd₁
    (fun u hu => by simpa [Matrix.transpose_transpose] using hT u hu)
  rwa [hammingNorm_swapBlocks] at hmain
end QECCertificates
