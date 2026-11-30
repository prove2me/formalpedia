-- Prove2me | solution 1 for P2M_BN___bilinear_cde96c5c2956
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:47:50.819031+00:00
-- url     : https://prove2.me/submissions/e4719a46-1594-4c25-a5b2-9cbeca9bc6be

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Theorems.hex_07.hex_6c.Thm_P2M_BN_dotProduct_inv___6836163bef49
import Theorems.hex_8b.hex_10.Thm_P2M_BN_dotProduct___eq_inv___aa301d51e472
import Theorems.hex_3a.hex_4b.Thm_BN_a0_pos
import Theorems.hex_06.hex_8c.Thm_P2M_BN___add_a0_ne_zero_0566909c5143


set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution (γ : ℝ) (hq : ∀ i, 0 < q i) (hγ : 0 < γ) (z w : Fin 3 → ℝ) :
    z ⬝ᵥ 𝒦 t q γ *ᵥ w =
      Δ t q * ((𝒜 t q)⁻¹ *ᵥ z) 2 * (Δ t q * ((𝒜 t q)⁻¹ *ᵥ w) 2) / (Δ t q * D2 t q) +
        (a0 t q * z 1 + Real.sqrt 2 * m t q 1 * z 0) *
            (a0 t q * w 1 + Real.sqrt 2 * m t q 1 * w 0) / (a0 t q * D2 t q) +
          γ * z 0 * w 0 / (a0 t q * (γ + a0 t q)) := by
  have ha : a0 t q ≠ 0 := (a0_pos t q hq).ne'
  have hγa : γ + a0 t q ≠ 0 := γ_add_a0_ne_zero t q γ hq hγ
  rw [dotProduct_𝒦_eq_inv_𝒜 t q γ hq hγ z w, dotProduct_inv_𝒜 t q hq z w]
  field_simp [ha, hγa]
  ring
end BN
