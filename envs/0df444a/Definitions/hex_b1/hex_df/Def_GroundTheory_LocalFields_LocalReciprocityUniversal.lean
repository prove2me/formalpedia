-- Prove2me | Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
-- name    : GroundTheory_LocalFields_LocalReciprocityUniversal
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:57:44.983048+00:00
-- url     : https://prove2.me/theorems/b1df945d-0223-52bc-9e27-07316f06eb99
-- title:
--   Local Reciprocity Universal
-- statement:
--   Definitions and structural lemmas for Local Reciprocity Universal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalReciprocityUniversal.lean

import Mathlib
import Definitions.hex_ea.hex_7c.Def_GroundTheory_LocalFields_LocalReciprocityFinite
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_7a.hex_b3.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_commutator_le
import Theorems.hex_8c.hex_8a.Thm_GroundTheory_LocalField_Abstract_coe_conjHom
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_30.hex_91.Thm_GroundTheory_LocalField_Abstract_isOpen_multiples
import Theorems.hex_52.hex_33.Thm_GroundTheory_LocalField_Abstract_limitConj_mk
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_b2.hex_95.Thm_GroundTheory_LocalField_coe_conjUnits
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_bc.hex_e9.Thm_GroundTheory_LocalField_isDiscreteModule_units
import Theorems.hex_2f.hex_0e.Thm_GroundTheory_LocalField_localClassFieldData_deg
import Theorems.hex_45.hex_73.Thm_GroundTheory_LocalField_localClassFieldData_val
import Theorems.hex_04.hex_b8.Thm_GroundTheory_LocalField_localClassFieldTheory_deg
import Theorems.hex_83.hex_4a.Thm_GroundTheory_LocalField_localClassFieldTheory_val
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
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
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.coe_conjUnits
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.localClassFieldData_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldData_val
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_val
attribute [local simp] GroundTheory.LocalField.maximalUnramifiedExtensionGaloisEquiv_apply
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply


set_option autoImplicit false
namespace GroundTheory.LocalField
open Abstract ValuativeRel
section Group
variable {G : Type*} [Group G] {M : Type*} [Group M] [IsMulCommutative M]
theorem commutator_le_ker_of_isMulCommutative (f : G →* M) : commutator G ≤ f.ker := by
  rw [commutator, Subgroup.commutator_le]
  intro a _ b _
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  exact mul_comm' _ _
end Group
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
section Top
variable (K Ω) in

def topSubtype : ((⊤ : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω)) →* (Ω ≃ₐ[K] Ω) :=
  Subgroup.subtype _
theorem continuous_topSubtype : Continuous (topSubtype K Ω) :=
  continuous_subtype_val
variable (K Ω) in

def topSubtypeInv : (Ω ≃ₐ[K] Ω) →* ((⊤ : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω)) where
  toFun g := ⟨g, Subgroup.mem_top g⟩
  map_one' := rfl
  map_mul' _ _ := rfl
theorem continuous_topSubtypeInv : Continuous (topSubtypeInv K Ω) :=
  continuous_id.subtype_mk _
variable (K Ω) in

noncomputable def topAbelianizationEquiv :
    TopologicalAbelianization ((⊤ : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω)) ≃*
      TopologicalAbelianization (Ω ≃ₐ[K] Ω) where
  toFun := topologicalAbelianizationMap (topSubtype K Ω) continuous_topSubtype
  invFun := topologicalAbelianizationMap (topSubtypeInv K Ω) continuous_topSubtypeInv
  left_inv y := by
    induction y using QuotientGroup.induction_on with
    | H g => rfl
  right_inv y := by
    induction y using QuotientGroup.induction_on with
    | H g => rfl
  map_mul' := map_mul _
@[simp]
theorem topAbelianizationEquiv_mk (g : ((⊤ : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω))) :
    topAbelianizationEquiv K Ω (g : TopologicalAbelianization _) =
      ((g : Ω ≃ₐ[K] Ω) : TopologicalAbelianization (Ω ≃ₐ[K] Ω)) :=
  rfl
end Top
section Restrict
variable (L : IntermediateField K Ω) [FiniteDimensional K L] [IsGalois K L]
omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem ker_restrictNormalHom :
    (AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) L).ker = L.fixingSubgroup := by
  ext σ
  have hc : ∀ y : L, (((σ.restrictNormal L) y : L) : Ω) = σ y :=
    fun y => AlgEquiv.restrictNormal_commutes _ _ y
  rw [MonoidHom.mem_ker, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    have := congrArg (fun τ : L ≃ₐ[K] L => ((τ ⟨x, hx⟩ : L) : Ω)) h
    simp only [AlgEquiv.restrictNormalHom_apply, hc, AlgEquiv.one_apply] at this
    exact this
  · intro h
    ext x
    simp only [AlgEquiv.restrictNormalHom_apply, hc, AlgEquiv.one_apply]
    exact h x x.2
variable [IsMulCommutative (L ≃ₐ[K] L)]
omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem topologicalClosure_commutator_le_ker_restrictNormalHom :
    (commutator (Ω ≃ₐ[K] Ω)).topologicalClosure ≤
      (AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) L).ker := by
  refine Subgroup.topologicalClosure_minimal _ (commutator_le_ker_of_isMulCommutative _) ?_
  rw [ker_restrictNormalHom]
  exact Subgroup.isClosed_of_isOpen _ (L.fixingSubgroup_isOpen)
noncomputable def abelianRestrict : TopologicalAbelianization (Ω ≃ₐ[K] Ω) →* (L ≃ₐ[K] L) :=
  QuotientGroup.lift _ (AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) L)
    (topologicalClosure_commutator_le_ker_restrictNormalHom L)
theorem isAbelianExtension_fixingOpenSubgroup : IsAbelianExtension ⊤ (fixingOpenSubgroup L) := by
  refine ⟨le_top, ?_⟩
  rw [← ker_restrictTop]
  exact commutator_le_ker_of_isMulCommutative _
end Restrict
section Universal
variable (K Ω) in

noncomputable def localReciprocityLimit : Kˣ →* TopologicalAbelianization (Ω ≃ₐ[K] Ω) :=
  haveI := isDiscreteModule_units (K := K) (Ω := Ω)
  (topAbelianizationEquiv K Ω).toMonoidHom.comp
    (((localClassFieldData K Ω).reciprocityLimit (classFieldAxiom_units K Ω) ⊤).comp
      (baseUnitsEquiv (K := K) (Ω := Ω)).symm.toMonoidHom)
end Universal
section Degree
open ProfiniteInteger
variable (K Ω) in

noncomputable def unramifiedOpenSubgroup (n : ℕ+) : OpenSubgroup (Ω ≃ₐ[K] Ω) where
  toSubgroup := (AddSubgroup.toSubgroup (multiples n)).comap (unramifiedDegree K Ω)
  isOpen' := (isOpen_multiples n).preimage (continuous_toAdd.comp continuous_unramifiedDegree)
end Degree
section Abelian
variable (L : IntermediateField K Ω) [FiniteDimensional K L] [IsGalois K L]
  [IsMulCommutative (L ≃ₐ[K] L)]
omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [IsSepClosure K Ω]
  [FiniteDimensional K L] [IsGalois K L] in
theorem bijective_abelianizationOf :
    Function.Bijective (Abelianization.of : (L ≃ₐ[K] L) →* Abelianization (L ≃ₐ[K] L)) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun σ hσ => ?_, QuotientGroup.mk_surjective⟩
  rw [← MonoidHom.mem_ker, Abelianization.ker_of, commutator,
    Subgroup.commutator_eq_bot_iff_le_centralizer.2 (fun x _ y _ => mul_comm' y x)] at hσ
  exact hσ
noncomputable def localReciprocityAbelian : (L ≃ₐ[K] L) ≃* Kˣ ⧸ (normUnits K L).range :=
  (MulEquiv.ofBijective _ (bijective_abelianizationOf L)).trans (localReciprocity L)
end Abelian
section Absolute
noncomputable def localReciprocityAbsolute [CharZero K] :
    Kˣ →* Field.absoluteGaloisGroupAbelianization K :=
  localReciprocityLimit K (AlgebraicClosure K)
end Absolute
end GroundTheory.LocalField


