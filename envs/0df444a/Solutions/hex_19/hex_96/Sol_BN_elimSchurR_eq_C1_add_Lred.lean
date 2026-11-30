-- Prove2me | solution 1 for BN.elimSchurR_eq_C1_add_Lred
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:59:46.014593+00:00
-- url     : https://prove2.me/submissions/416f6c27-dd04-4be3-9c92-87cbdc1ca149

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Theorems.hex_fc.hex_28.Thm_BN_elimSchurR_eq_woodbury
import Theorems.hex_9b.hex_43.Thm_BN_configC1_eq_conj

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
theorem _root_.solution (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hρ : ∀ j, 0 < ρ j) (hx : ∀ j, 0 ≤ x j) (hγ : 0 < configγ s t ρ x) :
    elimSchurR s t ρ x =
      configC1 s t ρ x + configLred s t ρ x hs hρ hγ := by
  rw [elimSchurR_eq_woodbury s t ρ x hs ht hρ hx hγ,
    configC1_eq_conj s t ρ x hs hρ hγ]
  abel
end BN
