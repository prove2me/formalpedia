-- Prove2me | solution 1 for SoberonConvexBody.equipartitionWalsh_of_equalCellMasses
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:13:42.791106+00:00
-- url     : https://prove2.me/submissions/bf0d13bb-c9dd-4636-9580-d7fafaa40408

import Mathlib
import Definitions.hex_5d.hex_21.Def_SoberonConvexBody_SupportExpansion
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_30.hex_c9.Def_SoberonConvexBody_Main
import Theorems.hex_46.hex_70.Thm_SoberonConvexBody_Cells_equalCellMasses_iff_cellWalsh_zero
import Theorems.hex_6e.hex_38.Thm_SoberonConvexBody_Cells_integral_signCharacter_eq_cellWalsh


set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
namespace SoberonConvexBody
theorem _root_.solution
    (μ : Measure E4) [IsFiniteMeasure μ] (c : HyperplaneCfg)
    (h : Cells.EqualCellMasses μ c) : EquipartitionWalsh μ c := by
  have hcell : ∀ I : Walsh4.Index, I.Nonempty → Cells.cellWalsh μ c I = 0 :=
    (Cells.equalCellMasses_iff_cellWalsh_zero μ c).mp h
  intro I hI
  rw [walsh, Cells.integral_signCharacter_eq_cellWalsh]
  exact hcell I hI
end SoberonConvexBody
