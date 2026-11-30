-- Prove2me | solution 1 for P2M_BN___factor_0f5870720006
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:55:43.650168+00:00
-- url     : https://prove2.me/submissions/80612a30-0f16-440e-b1c5-318715ef193a

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Theorems.hex_24.hex_38.Thm_P2M_BN___bilinear_cde96c5c2956
import Theorems.hex_a5.hex_59.Thm_P2M_BN_N_eq___inv_U_9d81effb1d6c
import Theorems.hex_86.hex_22.Thm_BN_U_zero
import Theorems.hex_16.hex_9d.Thm_BN_U_weighted
import Theorems.hex_3a.hex_4b.Thm_BN_a0_pos
import Theorems.hex_06.hex_8c.Thm_P2M_BN___add_a0_ne_zero_0566909c5143


set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution (γ : ℝ) (hq : ∀ i, 0 < q i) (hγ : 0 < γ) (x y : ℝ) :
    U t q γ x ⬝ᵥ 𝒦 t q γ *ᵥ U t q γ y =
      N t q x * N t q y / (Δ t q * D2 t q) +
        2 * P t q x * P t q y / (a0 t q * D2 t q) +
          Z t q γ x * Z t q γ y / (γ * a0 t q * (γ + a0 t q)) := by
  have ha : a0 t q ≠ 0 := (a0_pos t q hq).ne'
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hγa : γ + a0 t q ≠ 0 := γ_add_a0_ne_zero t q γ hq hγ
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [𝒦_bilinear t q γ hq hγ (U t q γ x) (U t q γ y)]
  rw [← N_eq_Δ_inv_U t q γ hq x, ← N_eq_Δ_inv_U t q γ hq y]
  rw [U_weighted t q γ x hγ, U_weighted t q γ y hγ]
  rw [U_zero t q γ x hγ, U_zero t q γ y hγ]
  field_simp [ha, hγ0, hγa]
  rw [hsq]
  ring
end BN
