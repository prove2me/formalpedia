-- Prove2me | solution 1 for QECCertificates.hgp_X_distance_ge_of_H1Ker_trivial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T12:09:52.579269+00:00
-- url     : https://prove2.me/submissions/851b80fd-f1fe-4141-b6a0-d0a73e82d2f8

module
public import Definitions.hex_d1.hex_0c.Def_LeanPool_QECCertificates_GF2_HGPCompression
public import Definitions.hex_e4.hex_c7.Def_LeanPool_QECCertificates_GF2_Canonical
public import Definitions.hex_d7.hex_d1.Def_LeanPool_QECCertificates_GF2_KernelBasis
public import Definitions.hex_c2.hex_8f.Def_LeanPool_QECCertificates_GF2_HGPCleaning
public import Theorems.hex_16.hex_77.Thm_QECCertificates_blockL_rows_mem_of_H1Ker_trivial
public import Theorems.hex_6f.hex_4c.Thm_QECCertificates_hgp_X_distance_ge_of_rowClean_free
public import Theorems.hex_e2.hex_d6.Thm_QECCertificates_hgpHX_mulVec_eq_zero_iff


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
    (hv : hgpHX H₁ H₂ *ᵥ v = 0)
    (hlog : v ∉ (hgpHZ H₁ H₂).certificateRowSpace) {d₂T : ℕ}
    (hd₂ : ∀ w : Vec r₂, w ≠ 0 → H₂.transpose *ᵥ w = 0 → d₂T ≤ hammingNorm w)
    (hT : ∀ u : Vec n₁, H₁ *ᵥ u = 0 → u = 0) :
    d₂T ≤ hammingNorm v :=
  hgp_X_distance_ge_of_rowClean_free H₁ H₂ hv hlog hd₂ fun a =>
    blockL_rows_mem_of_H1Ker_trivial (H₁ := H₁) (H₂ := H₂)
      ((hgpHX_mulVec_eq_zero_iff H₁ H₂ v).mp hv) hT a
end QECCertificates
