-- Prove2me | solution 1 for GroundTheory.LocalField.injective_localArtinMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:06:00.458688+00:00
-- url     : https://prove2.me/submissions/8650455a-48ee-4a6a-82aa-33e6bcd0007e

import Mathlib
import Definitions.hex_56.hex_2b.Def_GroundTheory_LocalFields_MaximalAbelianExtension
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Definitions.hex_7c.hex_51.Def_GroundTheory_LocalFields_Existence
import Definitions.hex_4e.hex_94.Def_GroundTheory_LocalFields_LocalArtinMap
import Theorems.hex_9f.hex_d9.Thm_GroundTheory_LocalField_eq_one_of_forall_mem_unitFiltration
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_8c.hex_8a.Thm_GroundTheory_LocalField_Abstract_coe_conjHom
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_52.hex_33.Thm_GroundTheory_LocalField_Abstract_limitConj_mk
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_25.hex_45.Thm_GroundTheory_LocalField_abelianRestrict_mk
import Theorems.hex_b2.hex_95.Thm_GroundTheory_LocalField_coe_conjUnits
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_68.hex_7f.Thm_GroundTheory_LocalField_exists_range_normUnits_eq
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_d9.hex_5d.Thm_GroundTheory_LocalField_integerToCompleted_apply
import Theorems.hex_da.hex_ea.Thm_GroundTheory_LocalField_isOpen_unitFiltrationUnits
import Theorems.hex_97.hex_3f.Thm_GroundTheory_LocalField_ker_localReciprocityLimit
import Theorems.hex_2f.hex_0e.Thm_GroundTheory_LocalField_localClassFieldData_deg
import Theorems.hex_45.hex_73.Thm_GroundTheory_LocalField_localClassFieldData_val
import Theorems.hex_04.hex_b8.Thm_GroundTheory_LocalField_localClassFieldTheory_deg
import Theorems.hex_83.hex_4a.Thm_GroundTheory_LocalField_localClassFieldTheory_val
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_1d.hex_35.Thm_GroundTheory_LocalField_mem_unitFiltration_of_mem_range_normUnits
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_86.hex_6a.Thm_GroundTheory_LocalField_rootEval_C
import Theorems.hex_82.hex_ae.Thm_GroundTheory_LocalField_rootEval_X
import Theorems.hex_88.hex_3d.Thm_GroundTheory_LocalField_unitUniformizerPow_eq
import Theorems.hex_a2.hex_c8.Thm_GroundTheory_LocalField_unitsEquivIntProd_unitsIncl
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.Abstract.coe_conjHom
attribute [local simp] GroundTheory.LocalField.Abstract.cosetConj_mk
attribute [local simp] GroundTheory.LocalField.Abstract.limitConj_mk
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.abelianRestrict_mk
attribute [local simp] GroundTheory.LocalField.coe_conjUnits
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.integerToCompleted_apply
attribute [local simp] GroundTheory.LocalField.localClassFieldData_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldData_val
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_val
attribute [local simp] GroundTheory.LocalField.maximalUnramifiedExtensionGaloisEquiv_apply
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.rootEval_C
attribute [local simp] GroundTheory.LocalField.rootEval_X
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open Abstract ValuativeRel GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
namespace GroundTheory.LocalField
theorem _root_.solution : Function.Injective (localArtinMap K Ω) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have hker : x ∈ (localReciprocityLimit K Ω).ker := by
    rw [MonoidHom.mem_ker]
    exact (topologicalAbelianizationEquiv K Ω).injective (by rw [map_one]; exact hx)
  rw [ker_localReciprocityLimit, Subgroup.mem_iInf] at hker
  have hnorm : ∀ (L : IntermediateField K Ω) [FiniteDimensional K L], x ∈ (normUnits K L).range :=
    fun L _ => hker ⟨L, inferInstance⟩
  have hopen : ∀ (H : Subgroup Kˣ) [H.FiniteIndex], IsOpen (H : Set Kˣ) → x ∈ H := by
    intro H _ hH
    obtain ⟨L, hL, -, -, hLH⟩ := exists_range_normUnits_eq (Ω := Ω) H hH
    rw [← hLH]
    exact hnorm L
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  set e := unitsEquivIntProd hπ
  have hk : (e x).1 = 1 := by
    set k := Multiplicative.toAdd (e x).1 with hk
    let f : Kˣ →* Multiplicative (ZMod (k.natAbs + 1)) :=
      (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod (k.natAbs + 1)))).comp
        ((MonoidHom.fst _ _).comp e.toMonoidHom)
    have hfo : IsOpen (f.ker : Set Kˣ) := by
      refine Subgroup.isOpen_mono (H₁ := unitFiltrationUnits K 0) ?_ (isOpen_unitFiltrationUnits 0)
      rintro _ ⟨u, -, rfl⟩
      simp [f, e, unitsEquivIntProd_unitsIncl]
    have hfx := hopen f.ker hfo
    rw [MonoidHom.mem_ker] at hfx
    have h0 : ((k : ℤ) : ZMod (k.natAbs + 1)) = 0 := by
      simpa [f, k] using hfx
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have : k = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h0 (by simp only [Int.natAbs_natCast]; omega)
    rw [← ofAdd_toAdd (e x).1, ← hk, this, ofAdd_zero]
  set u := (e x).2
  have hxu : x = unitsIncl K u := by
    apply e.injective
    rw [unitsEquivIntProd_unitsIncl, ← hk]
  let := algebraicValuativeRel K Ω
  let := algebraicTopology K Ω
  have := algebraicValuativeRel_valuativeExtension K Ω
  have := algebraicTopology_isValuativeTopology K Ω
  have : IsSepClosed Ω := IsSepClosure.sep_closed K
  have hf := isLubinTateSeries_ltPoly π
  have hu : u = 1 := by
    refine eq_one_of_forall_mem_unitFiltration fun n hn => ?_
    refine mem_unitFiltration_of_mem_range_normUnits (Ω := Ω) hπ hf hn u 0 ?_
    rw [unitUniformizerPow_eq, zpow_zero, one_mul, ← hxu]
    exact hnorm _
  rw [hxu, hu, map_one]
end GroundTheory.LocalField
