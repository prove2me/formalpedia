-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.vcPoint_scaleVC_toPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:58:33.264725+00:00
-- url     : https://prove2.me/submissions/25996c48-aecf-4e3f-a60f-bd3f7564efbd

import Mathlib
import Definitions.hex_56.hex_dc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionIso
import Definitions.hex_22.hex_2c.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantHomothety
import Definitions.hex_d4.hex_8b.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticConstant
import Definitions.hex_fc.hex_ad.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformization
import Theorems.hex_7e.hex_4a.Thm_GroundTheory_Global_Elliptic_mem_lattice_iff_of_scale
import Theorems.hex_e2.hex_cb.Thm_GroundTheory_Global_Elliptic_weierstrassP_scale
import Theorems.hex_ed.hex_7d.Thm_GroundTheory_Global_Elliptic_derivWeierstrassP_scale
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_e9.hex_bd.Thm_GroundTheory_Global_Elliptic_torusEquivPoint_mk
import Theorems.hex_c5.hex_0b.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_one
import Theorems.hex_39.hex_45.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_two
import Theorems.hex_39.hex_aa.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_zero
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_9b.hex_69.Thm_P2M_GroundTheory_Global_Elliptic_latticeOfTau____29e4a99442e2
import Theorems.hex_03.hex_77.Thm_P2M_GroundTheory_Global_Elliptic_latticeOfTau____cd64e51b6620
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply
attribute [local simp] GroundTheory.Global.Elliptic.torusEquivPoint_mk
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_one
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_two
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_zero
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] P2M_GroundTheory_Global_Elliptic_latticeOfTau____29e4a99442e2
attribute [local simp] P2M_GroundTheory_Global_Elliptic_latticeOfTau____cd64e51b6620



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Complex Filter Topology Set WeierstrassCurve GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {L L' : PeriodPair} {c : ℂ}
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (hc : c ≠ 0) (h : (L'.lattice : Set ℂ) = (c * ·) '' L.lattice)
    (z : ℂ) : vcPoint (scaleVC hc) (scaleVC_smul hc h) (toPoint L z) = toPoint L' (c * z) := by
  by_cases hz : z ∈ L.lattice
  · rw [toPoint_of_mem hz, toPoint_of_mem ((mem_lattice_iff_of_scale hc h z).2 hz)]
    rfl
  · have hz' : c * z ∉ L'.lattice := fun h' ↦ hz ((mem_lattice_iff_of_scale hc h z).1 h')
    rw [toPoint_of_notMem hz, toPoint_of_notMem hz', vcPoint_some]
    apply point_some_congr
    · simp only [vcX, scaleVC, weierstrassP_scale hc h, Units.val_inv_eq_inv_val, Units.val_mk0,
        sub_zero]
      ring
    · simp only [vcY, scaleVC, derivWeierstrassP_scale hc h, Units.val_inv_eq_inv_val,
        Units.val_mk0, sub_zero, zero_mul]
      ring
end GroundTheory.Global.Elliptic
