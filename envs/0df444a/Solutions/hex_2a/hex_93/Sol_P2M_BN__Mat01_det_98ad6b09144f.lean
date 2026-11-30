-- Prove2me | solution 1 for P2M_BN__Mat01_det_98ad6b09144f
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:50:19.673699+00:00
-- url     : https://prove2.me/submissions/a7c1fe06-96ed-4278-beaf-26c55264ea18

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Theorems.hex_b2.hex_83.Thm_P2M_BN__Mat_zero_zero_59c9bec14ab5
import Theorems.hex_f3.hex_df.Thm_P2M_BN__Mat_one_zero_0a371f7dbcea
import Theorems.hex_5a.hex_14.Thm_P2M_BN__Mat_zero_one_b0fb2291dce9
import Theorems.hex_f0.hex_07.Thm_P2M_BN__Mat_one_one_c859e53d4cae
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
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
theorem _root_.solution (γ : ℝ) (_hq : ∀ i, 0 < q i) (hγ : 0 < γ) :
    ((𝒦Mat t q γ).submatrix Fin.castSucc Fin.castSucc).det =
      D2 t q * (γ + a0 t q) / γ := by
  rw [det_fin_two]
  simp only [submatrix_apply, Fin.castSucc_zero]
  have c1 : Fin.castSucc (1 : Fin 2) = 1 := rfl
  simp only [c1, 𝒦Mat_zero_zero t q γ hγ, 𝒦Mat_one_one t q γ hγ, 𝒦Mat_zero_one t q γ hγ,
    𝒦Mat_one_zero t q γ hγ]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hγ.ne']
  rw [hsq]
  simp [D2, a0]
  ring
end BN
