-- Prove2me | solution 1 for P2M_BN_dotProduct_inv___6836163bef49
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:39:06.091745+00:00
-- url     : https://prove2.me/submissions/611b44d1-4e57-48f3-9142-0a0e39611051

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Theorems.hex_e3.hex_f8.Thm_BN_bilinear_complete_last
import Theorems.hex_b7.hex_89.Thm_P2M_BN_inv___two_two_f1bdba7b7460
import Theorems.hex_de.hex_79.Thm_P2M_BN_schur_inv___3d332eeed3b6
import Theorems.hex_d3.hex_af.Thm_P2M_BN_inv___isHermitian_e513902a1aa5
import Theorems.hex_5f.hex_d5.Thm_BN_leading2_inv_bilinear
import Theorems.hex_07.hex_88.Thm_BN_D2_pos
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_f8.hex_9a.Thm_P2M_BN___pos_f07458b89e97
attribute [local simp] BN.v_one
attribute [local simp] BN.v_two
attribute [local simp] BN.v_zero



set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution (hq : ∀ i, 0 < q i) (z w : Fin 3 → ℝ) :
    z ⬝ᵥ (𝒜 t q)⁻¹ *ᵥ w =
      Δ t q * ((𝒜 t q)⁻¹ *ᵥ z) 2 * (Δ t q * ((𝒜 t q)⁻¹ *ᵥ w) 2) / (Δ t q * D2 t q) +
        (a0 t q * z 1 + Real.sqrt 2 * m t q 1 * z 0) *
            (a0 t q * w 1 + Real.sqrt 2 * m t q 1 * w 0) / (a0 t q * D2 t q) +
          z 0 * w 0 / a0 t q := by
  have h22 : (𝒜 t q)⁻¹ 2 2 ≠ 0 := by
    rw [inv_𝒜_two_two t q hq]
    exact div_ne_zero (D2_pos t q hq).ne' (Δ_pos t q hq).ne'
  have hΔ : Δ t q ≠ 0 := (Δ_pos t q hq).ne'
  have hD : D2 t q ≠ 0 := (D2_pos t q hq).ne'
  rw [bilinear_complete_last _ (inv_𝒜_isHermitian t q hq) z w h22]
  have h00 := schur_inv_𝒜 t q hq 0 0
  have h01 := schur_inv_𝒜 t q hq 0 1
  have h10 := schur_inv_𝒜 t q hq 1 0
  have h11 := schur_inv_𝒜 t q hq 1 1
  simp only [Fin.castSucc_zero] at h00 h01 h10 h11
  have c1 : Fin.castSucc (1 : Fin 2) = 1 := rfl
  simp only [c1] at h00 h01 h10 h11
  rw [h00, h01, h10, h11]
  have hreassoc :
      ((𝒜 t q)⁻¹ *ᵥ z) 2 * ((𝒜 t q)⁻¹ *ᵥ w) 2 / (𝒜 t q)⁻¹ 2 2 +
          z 0 * w 0 * ((𝒜 t q).submatrix Fin.castSucc Fin.castSucc)⁻¹ 0 0 +
          z 0 * w 1 * ((𝒜 t q).submatrix Fin.castSucc Fin.castSucc)⁻¹ 0 1 +
          z 1 * w 0 * ((𝒜 t q).submatrix Fin.castSucc Fin.castSucc)⁻¹ 1 0 +
          z 1 * w 1 * ((𝒜 t q).submatrix Fin.castSucc Fin.castSucc)⁻¹ 1 1 =
      ((𝒜 t q)⁻¹ *ᵥ z) 2 * ((𝒜 t q)⁻¹ *ᵥ w) 2 / (𝒜 t q)⁻¹ 2 2 +
        (z 0 * w 0 * ((𝒜 t q).submatrix Fin.castSucc Fin.castSucc)⁻¹ 0 0 +
          z 0 * w 1 * ((𝒜 t q).submatrix Fin.castSucc Fin.castSucc)⁻¹ 0 1 +
          z 1 * w 0 * ((𝒜 t q).submatrix Fin.castSucc Fin.castSucc)⁻¹ 1 0 +
          z 1 * w 1 * ((𝒜 t q).submatrix Fin.castSucc Fin.castSucc)⁻¹ 1 1) := by
    ring
  rw [hreassoc, leading2_inv_bilinear t q hq (z 0) (z 1) (w 0) (w 1)]
  have hfirst (u v : ℝ) :
      u * v / (𝒜 t q)⁻¹ 2 2 =
        Δ t q * u * (Δ t q * v) / (Δ t q * D2 t q) := by
    have hp := inv_𝒜_two_two t q hq
    rw [hp]
    field_simp [hΔ, hD]
  rw [hfirst (((𝒜 t q)⁻¹ *ᵥ z) 2) (((𝒜 t q)⁻¹ *ᵥ w) 2)]
  ring
end BN
