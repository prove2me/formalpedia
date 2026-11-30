-- Prove2me | solution 1 for BN.det_elimGramZY_factor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:18:49.010327+00:00
-- url     : https://prove2.me/submissions/60ead865-94f8-4e12-82c9-75eb1ae833ad

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Theorems.hex_40.hex_f2.Thm_BN_det_smul_row_col
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
import Theorems.hex_f9.hex_e5.Thm_BN_yVec_one
import Theorems.hex_00.hex_60.Thm_BN_yVec_zero
import Theorems.hex_1f.hex_54.Thm_BN_z0_one
import Theorems.hex_b0.hex_45.Thm_BN_z0_zero
import Theorems.hex_19.hex_4c.Thm_BN_zVec_one
import Theorems.hex_34.hex_bc.Thm_BN_zVec_zero
attribute [local simp] BN.posPart_apply
attribute [local simp] BN.yVec_one
attribute [local simp] BN.yVec_zero
attribute [local simp] BN.z0_one
attribute [local simp] BN.z0_zero
attribute [local simp] BN.zVec_one
attribute [local simp] BN.zVec_zero



set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset
namespace BN
theorem _root_.solution (s t : Fin k → ℝ) (ρval xval : ℝ) {m : ℕ}
    (e : Fin m → Fin k) (jidx : Fin k) :
    (elimGramZY s t ρval xval e jidx).det =
      (∏ a, if a = Fin.last m then ρval else s (elimSnoc e jidx a)) *
        (∏ b, s (elimSnoc e jidx b)) *
          (elimKernelMinorZY t xval e jidx).det := by
  have hfun :
      elimGramZY s t ρval xval e jidx =
        of fun a b ↦
          (if a = Fin.last m then ρval else s (elimSnoc e jidx a)) *
            s (elimSnoc e jidx b) *
              elimKernelMinorZY t xval e jidx a b := by
    ext a b
    simp only [elimGramZY, elimKernelMinorZY, elimKernelZZ, elimKernelZY, of_apply]
    split_ifs <;> ring
  rw [hfun]
  exact det_smul_row_col
    (fun a ↦ if a = Fin.last m then ρval else s (elimSnoc e jidx a))
    (fun b ↦ s (elimSnoc e jidx b))
    (elimKernelMinorZY t xval e jidx)
end BN
