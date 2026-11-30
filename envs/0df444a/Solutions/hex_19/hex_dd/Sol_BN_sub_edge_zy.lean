-- Prove2me | solution 1 for BN.sub_edge_zy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:30:50.955996+00:00
-- url     : https://prove2.me/submissions/5b8f1c2a-2ab6-409f-a0f0-6b0c15f70727

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Theorems.hex_5e.hex_3a.Thm_BN_idxZ_ne_idxY
import Theorems.hex_fb.hex_46.Thm_BN_sub_single_apply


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
theorem _root_.solution (i : Fin k) (j : Fin p) (α : ConfigIdx k p) :
    (e (idxZ (p := p) i) - e (idxY (k := k) j)) α =
      if α = idxZ i then (1 : ℝ) else if α = idxY j then -1 else 0 :=
  sub_single_apply (idxZ_ne_idxY (p := p) i j) α
end BN
