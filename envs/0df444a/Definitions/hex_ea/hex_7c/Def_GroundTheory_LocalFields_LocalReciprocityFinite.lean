-- Prove2me | Definitions.hex_ea.hex_7c.Def_GroundTheory_LocalFields_LocalReciprocityFinite
-- name    : GroundTheory_LocalFields_LocalReciprocityFinite
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T08:34:13.129314+00:00
-- url     : https://prove2.me/theorems/ea7ce95d-4b28-5839-a3f5-f28b97e5dc37
-- title:
--   Local Reciprocity Finite
-- statement:
--   Definitions and structural lemmas for Local Reciprocity Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalReciprocityFinite.lean

import Mathlib
import Definitions.hex_24.hex_44.Def_GroundTheory_LocalFields_LocalAxiom
import Definitions.hex_94.hex_b1.Def_GroundTheory_LocalFields_LocalReciprocityLimitAbstract
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_45.hex_d3.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_normal
import Theorems.hex_a3.hex_6a.Thm_GroundTheory_LocalField_Abstract_TateModel_normal
import Theorems.hex_8c.hex_8a.Thm_GroundTheory_LocalField_Abstract_coe_conjHom
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_52.hex_33.Thm_GroundTheory_LocalField_Abstract_limitConj_mk
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_82.hex_77.Thm_GroundTheory_LocalField_baseUnitsEquiv_norm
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
import Theorems.hex_21.hex_b5.Thm_GroundTheory_LocalField_unitsEquivOfForall_norm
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
section Transport
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
noncomputable def transportReciprocity {K' L' : OpenSubgroup (Ω ≃ₐ[K] Ω)} (hLK : L' ≤ K')
    [((L' : Subgroup (Ω ≃ₐ[K] Ω)).subgroupOf K').Normal] {Γ M : Type*} [Group Γ] [CommGroup M]
    (e : (K' : Subgroup (Ω ≃ₐ[K] Ω)) ⧸ (L' : Subgroup (Ω ≃ₐ[K] Ω)).subgroupOf K' ≃* Γ)
    (u : fixedModule Ωˣ (K' : Subgroup (Ω ≃ₐ[K] Ω)) ≃* M) (N : Subgroup M)
    (hN : (norm Ωˣ (K' : Subgroup (Ω ≃ₐ[K] Ω)) (L' : Subgroup (Ω ≃ₐ[K] Ω))).range.map
      (u : fixedModule Ωˣ (K' : Subgroup (Ω ≃ₐ[K] Ω)) →* M) = N) :
    Abelianization Γ ≃* M ⧸ N :=
  haveI := isDiscreteModule_units (K := K) (Ω := Ω)
  e.abelianizationCongr.symm.trans
    (((localClassFieldData K Ω).reciprocityAbEquiv hLK (classFieldAxiom_units K Ω)).trans
      (QuotientGroup.congr _ _ u hN))
end Transport
section Base
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  (L : IntermediateField K Ω) [FiniteDimensional K L] [IsGalois K L]
noncomputable def restrictTop :
    ((⊤ : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω)) →* (L ≃ₐ[K] L) :=
  (AlgEquiv.restrictNormalHom L).comp (⊤ : Subgroup (Ω ≃ₐ[K] Ω)).subtype
@[simp]
theorem restrictTop_apply (σ : ((⊤ : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω))) :
    restrictTop L σ = (σ : Ω ≃ₐ[K] Ω).restrictNormal L :=
  rfl
theorem restrictTop_surjective : Function.Surjective (restrictTop L) := fun τ => by
  obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) (E := Ω) τ
  exact ⟨⟨σ, Subgroup.mem_top σ⟩, hσ⟩
theorem ker_restrictTop :
    (restrictTop L).ker = (fixingOpenSubgroup L : Subgroup (Ω ≃ₐ[K] Ω)).subgroupOf
      ((⊤ : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω)) := by
  ext σ
  have hc : ∀ y : L, ((((σ : Ω ≃ₐ[K] Ω).restrictNormal L) y : L) : Ω) = (σ : Ω ≃ₐ[K] Ω) y :=
    fun y => AlgEquiv.restrictNormal_commutes _ _ y
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, coe_fixingOpenSubgroup,
    IntermediateField.mem_fixingSubgroup_iff, restrictTop_apply]
  constructor
  · intro h x hx
    have := congrArg (fun τ : L ≃ₐ[K] L => ((τ ⟨x, hx⟩ : L) : Ω)) h
    simp only [hc, AlgEquiv.one_apply] at this
    exact this
  · intro h
    ext x
    rw [hc, AlgEquiv.one_apply]
    exact h x x.2
instance normal_fixingOpenSubgroup_top :
    ((fixingOpenSubgroup L : Subgroup (Ω ≃ₐ[K] Ω)).subgroupOf
      ((⊤ : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω))).Normal := by
  rw [← ker_restrictTop]
  exact MonoidHom.normal_ker _
noncomputable def baseQuotientEquiv :
    ((⊤ : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω)) ⧸
        (fixingOpenSubgroup L : Subgroup (Ω ≃ₐ[K] Ω)).subgroupOf
          ((⊤ : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω)) ≃* (L ≃ₐ[K] L) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_restrictTop L).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (restrictTop_surjective L))
@[simp]
theorem baseQuotientEquiv_mk (σ : ((⊤ : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω))) :
    baseQuotientEquiv L (σ : _ ⧸ _) = (σ : Ω ≃ₐ[K] Ω).restrictNormal L :=
  rfl
theorem map_baseUnitsEquiv_range_norm :
    (norm Ωˣ ((⊤ : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω))
        (fixingOpenSubgroup L : Subgroup (Ω ≃ₐ[K] Ω))).range.map
      (baseUnitsEquiv (K := K) (Ω := Ω) : fixedModule Ωˣ (⊤ : Subgroup (Ω ≃ₐ[K] Ω)) →* Kˣ) =
      (normUnits K L).range := by
  haveI : (L.fixingSubgroup.subgroupOf ⊤).FiniteIndex :=
    inferInstanceAs (((fixingOpenSubgroup L : Subgroup (Ω ≃ₐ[K] Ω)).subgroupOf
      ((⊤ : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω))).FiniteIndex)
  ext y
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨_, (baseUnitsEquiv_norm L a).symm⟩
  · rintro ⟨b, rfl⟩
    refine ⟨_, ⟨(fixedModuleUnitsEquiv L).symm b, rfl⟩, ?_⟩
    change baseUnitsEquiv (Abstract.norm Ωˣ ⊤ L.fixingSubgroup _) = _
    rw [baseUnitsEquiv_norm, MulEquiv.apply_symm_apply]
noncomputable def localReciprocity : Abelianization (L ≃ₐ[K] L) ≃* Kˣ ⧸ (normUnits K L).range :=
  transportReciprocity (K' := ⊤) (L' := fixingOpenSubgroup L) le_top (baseQuotientEquiv L)
    baseUnitsEquiv (normUnits K L).range (map_baseUnitsEquiv_range_norm L)
end Base
section Frobenius
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
variable (K Ω) in

noncomputable def unramifiedFrobenius (L : IntermediateField K Ω) [Normal K L] : L ≃ₐ[K] L :=
  ((maximalUnramifiedExtensionFrobenius K Ω).liftNormal Ω).restrictNormal L
variable (L : IntermediateField K Ω) [FiniteDimensional K L] [IsGalois K L]
end Frobenius
section Relative
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [IsSepClosure K Ω] in

theorem finiteDimensional_of_le' {E F : IntermediateField K Ω} (h : E ≤ F) [FiniteDimensional K F] :
    FiniteDimensional K E :=
  FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap
    fun x y hxy => Subtype.ext (congrArg (fun z : F => (z : Ω)) hxy)
omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [IsSepClosure K Ω] in

theorem fixingOpenSubgroup_anti {L F : IntermediateField K Ω} [FiniteDimensional K L]
    [FiniteDimensional K F] (h : L ≤ F) : fixingOpenSubgroup F ≤ fixingOpenSubgroup L :=
  fun _ hx => IntermediateField.fixingSubgroup_antitone h hx
variable {E F : IntermediateField K Ω} (h : E ≤ F) [FiniteDimensional K F]
  [IsGalois E (IntermediateField.extendScalars h)]
theorem map_unitsEquivOfForall_range_norm (K' L' : OpenSubgroup (Ω ≃ₐ[K] Ω))
    (hK : E.fixingSubgroup = K') (hL : F.fixingSubgroup = L') :
    (norm Ωˣ (K' : Subgroup (Ω ≃ₐ[K] Ω)) (L' : Subgroup (Ω ≃ₐ[K] Ω))).range.map
      (unitsEquivOfForall (K' : Subgroup (Ω ≃ₐ[K] Ω)) E (mem_iff_forall_of_fixingSubgroup_eq _ hK) :
        fixedModule Ωˣ (K' : Subgroup (Ω ≃ₐ[K] Ω)) →* Eˣ) =
      (normUnits E (IntermediateField.extendScalars h)).range := by
  ext y
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨_, (unitsEquivOfForall_norm (K' : Subgroup (Ω ≃ₐ[K] Ω)) L' h hK hL a).symm⟩
  · rintro ⟨b, rfl⟩
    refine ⟨_, ⟨(unitsEquivOfForall (L' : Subgroup (Ω ≃ₐ[K] Ω)) (IntermediateField.extendScalars h)
      (mem_extendScalars_iff_forall _ h hL)).symm b, rfl⟩, ?_⟩
    change unitsEquivOfForall _ E _ (norm Ωˣ _ _ _) = _
    rw [unitsEquivOfForall_norm (K' : Subgroup (Ω ≃ₐ[K] Ω)) L' h hK hL, MulEquiv.apply_symm_apply]
noncomputable def relReciprocityOfFixingSubgroups (K' L' : OpenSubgroup (Ω ≃ₐ[K] Ω)) (hK : E.fixingSubgroup = K')
    (hL : F.fixingSubgroup = L') :
    Abelianization (IntermediateField.extendScalars h ≃ₐ[E] IntermediateField.extendScalars h) ≃*
      Eˣ ⧸ (normUnits E (IntermediateField.extendScalars h)).range :=
  haveI := (galoisTateModel (K' : Subgroup (Ω ≃ₐ[K] Ω)) L' h hK hL).normal
  transportReciprocity (K' := K') (L' := L')
    (fun _ hx => (galoisTateModel (K' : Subgroup (Ω ≃ₐ[K] Ω)) L' h hK hL).le hx)
    (galoisTateModel (K' : Subgroup (Ω ≃ₐ[K] Ω)) L' h hK hL).quotientEquiv
    (unitsEquivOfForall (K' : Subgroup (Ω ≃ₐ[K] Ω)) E (mem_iff_forall_of_fixingSubgroup_eq _ hK))
    _ (map_unitsEquivOfForall_range_norm h K' L' hK hL)
noncomputable def relLocalReciprocity :
    Abelianization (IntermediateField.extendScalars h ≃ₐ[E] IntermediateField.extendScalars h) ≃*
      Eˣ ⧸ (normUnits E (IntermediateField.extendScalars h)).range :=
  haveI := finiteDimensional_of_le' h
  relReciprocityOfFixingSubgroups h (fixingOpenSubgroup E) (fixingOpenSubgroup F) rfl rfl
end Relative
section NormSquare
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {E F : IntermediateField K Ω} (h : E ≤ F) [FiniteDimensional K F]
  [IsGalois E (IntermediateField.extendScalars h)]
  (L : IntermediateField K Ω) [FiniteDimensional K L] [IsGalois K L]
noncomputable def galRestrictField (hLF : L ≤ F) :
    (IntermediateField.extendScalars h ≃ₐ[E] IntermediateField.extendScalars h) →* (L ≃ₐ[K] L) :=
  haveI := finiteDimensional_of_le' h
  haveI := (galoisTateModel (fixingOpenSubgroup E : Subgroup (Ω ≃ₐ[K] Ω)) (fixingOpenSubgroup F)
    h rfl rfl).normal
  (baseQuotientEquiv L).toMonoidHom.comp
    ((galRestrict (le_top : fixingOpenSubgroup E ≤ ⊤)
      (fixingOpenSubgroup_anti hLF)).comp
      (galoisTateModel (fixingOpenSubgroup E : Subgroup (Ω ≃ₐ[K] Ω)) (fixingOpenSubgroup F)
        h rfl rfl).quotientEquiv.symm.toMonoidHom)
end NormSquare
section ConjSquare
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [IsSepClosure K Ω] in

theorem fixingSubgroup_map_conj (σ : Ω ≃ₐ[K] Ω) (E : IntermediateField K Ω) :
    (E.map (σ : Ω →ₐ[K] Ω)).fixingSubgroup = E.fixingSubgroup.map (MulAut.conj σ).toMonoidHom := by
  ext τ
  rw [mem_map_conj, IntermediateField.mem_fixingSubgroup_iff,
    IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro hτ y hy
    have := hτ (σ y) ⟨y, hy, rfl⟩
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
    exact this
  · rintro hτ _ ⟨y, hy, rfl⟩
    have := hτ y hy
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq] at this
    exact this
omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [IsSepClosure K Ω] in
theorem fixingSubgroup_eq_conjOpen (σ : Ω ≃ₐ[K] Ω) {E E₂ : IntermediateField K Ω}
    [FiniteDimensional K E] (hE : E.map (σ : Ω →ₐ[K] Ω) = E₂) :
    E₂.fixingSubgroup = (conjOpen σ (fixingOpenSubgroup E) : Subgroup (Ω ≃ₐ[K] Ω)) := by
  rw [← hE, fixingSubgroup_map_conj]
  rfl
omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [IsSepClosure K Ω] in
theorem apply_mem_of_map_eq (σ : Ω ≃ₐ[K] Ω) {E E₂ : IntermediateField K Ω}
    (hE : E.map (σ : Ω →ₐ[K] Ω) = E₂) {y : Ω} (hy : y ∈ E) : σ y ∈ E₂ := by
  rw [← hE]
  exact ⟨y, hy, rfl⟩
variable {E F : IntermediateField K Ω} (h : E ≤ F) [FiniteDimensional K F]
  [IsGalois E (IntermediateField.extendScalars h)] (σ : Ω ≃ₐ[K] Ω)
  {E₂ F₂ : IntermediateField K Ω} (h₂ : E₂ ≤ F₂) [FiniteDimensional K F₂]
  [IsGalois E₂ (IntermediateField.extendScalars h₂)]
  (hE : E.map (σ : Ω →ₐ[K] Ω) = E₂) (hF : F.map (σ : Ω →ₐ[K] Ω) = F₂)
omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [IsSepClosure K Ω]
  [FiniteDimensional K F] [IsGalois E (IntermediateField.extendScalars h)] [FiniteDimensional K F₂]
  [IsGalois E₂ (IntermediateField.extendScalars h₂)] in
include hE in

noncomputable def conjUnits : Eˣ →* E₂ˣ :=
  Units.map (((σ : Ω →+* Ω).comp (algebraMap E Ω)).codRestrict E₂ fun y =>
    apply_mem_of_map_eq σ hE y.2)
omit [IsGalois E₂ (IntermediateField.extendScalars h₂)] in
include hE hF in
theorem conj_mem_extendScalars (x : IntermediateField.extendScalars h) :
    σ (x : Ω) ∈ IntermediateField.extendScalars h₂ :=
  (IntermediateField.mem_extendScalars h₂).2
    (apply_mem_of_map_eq σ hF ((IntermediateField.mem_extendScalars h).1 x.2))
noncomputable def conjGal :
    (IntermediateField.extendScalars h ≃ₐ[E] IntermediateField.extendScalars h) →*
      (IntermediateField.extendScalars h₂ ≃ₐ[E₂] IntermediateField.extendScalars h₂) :=
  haveI := finiteDimensional_of_le' h
  haveI := (galoisTateModel (fixingOpenSubgroup E : Subgroup (Ω ≃ₐ[K] Ω)) (fixingOpenSubgroup F)
    h rfl rfl).normal
  (galoisTateModel (conjOpen σ (fixingOpenSubgroup E) : Subgroup (Ω ≃ₐ[K] Ω))
    (conjOpen σ (fixingOpenSubgroup F)) h₂ (fixingSubgroup_eq_conjOpen σ hE)
    (fixingSubgroup_eq_conjOpen σ hF)).quotientEquiv.toMonoidHom.comp
    ((galConj σ (fixingOpenSubgroup E) (fixingOpenSubgroup F)).comp
      (galoisTateModel (fixingOpenSubgroup E : Subgroup (Ω ≃ₐ[K] Ω)) (fixingOpenSubgroup F)
        h rfl rfl).quotientEquiv.symm.toMonoidHom)
end ConjSquare
end GroundTheory.LocalField


