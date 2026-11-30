-- Prove2me | solution 1 for BN.configL_posSemidef
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:39:25.938424+00:00
-- url     : https://prove2.me/submissions/3d692ba4-f840-40be-a168-a3ba0d41c039

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Theorems.hex_14.hex_a0.Thm_BN_IsCompletelyPositive_add
import Theorems.hex_2a.hex_10.Thm_BN_IsCompletelyPositive_smul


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
theorem _root_.solution (hs : ∀ i, 0 < s i) (hρ : ∀ j, 0 < ρ j) :
    (configL s t ρ x).PosSemidef := by
  unfold configL
  refine PosSemidef.add ?_ ?_
  · exact posSemidef_sum _ fun i _ =>
      (posSemidef_vecMulVec_self_star (R := ℝ)
        (e (idxZ0 : ConfigIdx k p) - e (idxZ (p := p) i))).smul (hs i).le
  · exact posSemidef_sum _ fun i _ => posSemidef_sum _ fun j _ =>
      (posSemidef_vecMulVec_self_star (R := ℝ)
        (e (idxZ (p := p) i) - e (idxY (k := k) j))).smul
        (mul_nonneg (mul_nonneg (hs i).le (hρ j).le) (sq_nonneg _))
end BN
