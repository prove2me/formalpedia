-- Prove2me | solution 1 for BN.configLred_eq_weightedLaplacian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:41:47.196052+00:00
-- url     : https://prove2.me/submissions/1f68db66-93a5-4627-9eb4-e86391813452

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Theorems.hex_77.hex_5e.Thm_BN_configLred_mulVec_one
import Theorems.hex_55.hex_50.Thm_BN_isSymm_mulVec_one_eq_weightedLaplacian
import Theorems.hex_a9.hex_5c.Thm_BN_configLred_isSymm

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
    configLred s t ρ x hs hρ hγ =
      ∑ j, ∑ ℓ,
        (if j < ℓ then -(configLred s t ρ x hs hρ hγ j ℓ) else 0) •
          vecMulVec (e j - e ℓ) (e j - e ℓ) :=
  isSymm_mulVec_one_eq_weightedLaplacian _
    (configLred_isSymm s t ρ x hs hρ hγ)
    (configLred_mulVec_one s t ρ x hs hρ hγ)
end BN
