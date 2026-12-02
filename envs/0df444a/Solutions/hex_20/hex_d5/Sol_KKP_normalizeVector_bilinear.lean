-- Prove2me | solution 1 for KKP.normalizeVector_bilinear
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T11:59:12.159737+00:00
-- url     : https://prove2.me/submissions/1994679a-91dd-42ab-a9e7-284803c4d8af

module
public import Definitions.hex_66.hex_84.Def_KKP_Witness
public import Definitions.hex_32.hex_c1.Def_KKP_Compression
public import Definitions.hex_ce.hex_53.Def_KKP_Certificate
public import Definitions.hex_1e.hex_bd.Def_KKP_SpectralWitness
public import Theorems.hex_e1.hex_61.Thm_KKPSpectral_BN_posPart_apply
attribute [local simp] KKPSpectral.BN.posPart_apply



set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix
namespace KKP
theorem _root_.solution {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    (u v : n → ℝ) :
    normalizeVector u ⬝ᵥ A *ᵥ normalizeVector v =
      (u ⬝ᵥ A *ᵥ v) / (Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v)) := by
  simp only [normalizeVector, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    div_eq_mul_inv, _root_.mul_inv_rev]
  ring
end KKP
