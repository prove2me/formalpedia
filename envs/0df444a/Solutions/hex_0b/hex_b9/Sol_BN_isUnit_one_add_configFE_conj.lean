-- Prove2me | solution 1 for BN.isUnit_one_add_configFE_conj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:39:33.774896+00:00
-- url     : https://prove2.me/submissions/bd0748f7-fcf4-4947-a6e9-94615ab45219

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Theorems.hex_21.hex_20.Thm_BN_configQ_pos
import Theorems.hex_31.hex_e8.Thm_BN_one_add_configFE_conj_inv
import Theorems.hex_71.hex_d9.Thm_P2M_BN__Mat_isUnit_dd71d659b929


set_option autoImplicit true
open Matrix
open scoped Matrix
open BN
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R : Type*} [CommRing R]
set_option linter.unusedSectionVars false
noncomputable section
open Finset
variable {k p : ℕ}
variable (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
namespace BN
theorem _root_.solution (hs : ∀ i, 0 < s i) (hρ : ∀ j, 0 < ρ j)
    (hγ : 0 < configγ s t ρ x) :
    IsUnit
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (configFE s t ρ x)ᵀ * (configLEE s t ρ x)⁻¹ * configFE s t ρ x) := by
  rw [one_add_configFE_conj_inv s t ρ x hs hρ hγ]
  exact 𝒦Mat_isUnit t (configQ s t ρ x) (configγ s t ρ x)
    (fun i => configQ_pos s t hρ x (hs i)) hγ
end BN
