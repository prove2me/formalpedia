-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.lattice_idealPeriodPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T17:43:40.039288+00:00
-- url     : https://prove2.me/submissions/547fd924-1ebe-40cf-92d1-c61b097ec49b

import Mathlib
import Definitions.hex_56.hex_dc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionIso
import Definitions.hex_b4.hex_8a.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionLattice
import Theorems.hex_37.hex_f4.Thm_GroundTheory_Global_Elliptic_mem_idealLattice
import Theorems.hex_dd.hex_a2.Thm_GroundTheory_Global_Elliptic_mem_span_idealBasis
import Theorems.hex_01.hex_2b.Thm_GroundTheory_Global_Elliptic_idealBasis_mem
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
open NumberField Module
open scoped nonZeroDivisors
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
variable (hK : finrank ℚ K = 2) [IsTotallyComplex K]
include hK
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (idealPeriodPair σ hK I).lattice = idealLattice σ I := by
  ext z
  rw [PeriodPair.mem_lattice, mem_idealLattice]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨m • idealBasis hK I 0 + n • idealBasis hK I 1, ?_, ?_⟩
    · rw [← FractionalIdeal.mem_coe]
      exact Submodule.add_mem _
        (Submodule.smul_of_tower_mem _ m (FractionalIdeal.mem_coe.2 (idealBasis_mem hK I 0)))
        (Submodule.smul_of_tower_mem _ n (FractionalIdeal.mem_coe.2 (idealBasis_mem hK I 1)))
    · simp [idealPeriodPair, zsmul_eq_mul]
  · rintro ⟨x, hx, rfl⟩
    rw [← mem_span_idealBasis hK (I := I), Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, rfl⟩ := hx
    refine ⟨c 0, c 1, ?_⟩
    simp [Fin.sum_univ_two, idealPeriodPair, zsmul_eq_mul]
end GroundTheory.Global.Elliptic
