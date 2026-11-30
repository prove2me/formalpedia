-- Prove2me | Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
-- name    : GroundTheory_LocalFields_LocalArtinTransport
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T14:12:19.262084+00:00
-- url     : https://prove2.me/theorems/3d070534-cfc5-5da2-95f3-86db66007aea
-- title:
--   Local Artin Transport
-- statement:
--   Definitions and structural lemmas for Local Artin Transport, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinTransport.lean

import Mathlib
import Definitions.hex_d9.hex_c5.Def_GroundTheory_LocalFields_LocalArtinUniqueness
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_8c.hex_8a.Thm_GroundTheory_LocalField_Abstract_coe_conjHom
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_52.hex_33.Thm_GroundTheory_LocalField_Abstract_limitConj_mk
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_25.hex_45.Thm_GroundTheory_LocalField_abelianRestrict_mk
import Theorems.hex_b2.hex_95.Thm_GroundTheory_LocalField_coe_conjUnits
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_7a.hex_09.Thm_GroundTheory_LocalField_exists_finite_abelian_mem
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_d9.hex_5d.Thm_GroundTheory_LocalField_integerToCompleted_apply
import Theorems.hex_2f.hex_0e.Thm_GroundTheory_LocalField_localClassFieldData_deg
import Theorems.hex_45.hex_73.Thm_GroundTheory_LocalField_localClassFieldData_val
import Theorems.hex_04.hex_b8.Thm_GroundTheory_LocalField_localClassFieldTheory_deg
import Theorems.hex_83.hex_4a.Thm_GroundTheory_LocalField_localClassFieldTheory_val
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_86.hex_6a.Thm_GroundTheory_LocalField_rootEval_C
import Theorems.hex_82.hex_ae.Thm_GroundTheory_LocalField_rootEval_X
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
namespace GroundTheory.LocalField
open ValuativeRel
section Semilinear
variable {K K' A B : Type*} [Field K] [Field K'] [Field A] [Field B] [Algebra K A] [Algebra K' B]
  (e : K ≃+* K') (f : A ≃+* B) (hf : ∀ x : K, f (algebraMap K A x) = algebraMap K' B (e x))
include hf in
theorem symm_algebraMap_transport (x : K') : f.symm (algebraMap K' B x) = algebraMap K A (e.symm x) := by
  rw [RingEquiv.symm_apply_eq, hf, RingEquiv.apply_symm_apply]
include hf in
theorem comp_algebraMap_transport :
    (algebraMap K' B).comp e.toRingHom = (f : A →+* B).comp (algebraMap K A) := by
  ext x
  exact (hf x).symm
def galTransport : (A ≃ₐ[K] A) ≃* (B ≃ₐ[K'] B) where
  toFun σ :=
    { (f.symm.trans σ.toRingEquiv).trans f with
      commutes' := fun c => by
        simp only [RingEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe, EquivLike.coe_coe,
          RingEquiv.coe_trans, Function.comp_apply, symm_algebraMap_transport e f hf,
          AlgEquiv.coe_ringEquiv, AlgEquiv.commutes, hf, RingEquiv.apply_symm_apply] }
  invFun τ :=
    { (f.trans τ.toRingEquiv).trans f.symm with
      commutes' := fun c => by
        simp only [RingEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe, EquivLike.coe_coe,
          RingEquiv.coe_trans, Function.comp_apply, hf, AlgEquiv.coe_ringEquiv, AlgEquiv.commutes,
          symm_algebraMap_transport e f hf, RingEquiv.symm_apply_apply] }
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  map_mul' _ _ := by ext; simp
include e f hf in
theorem isMulCommutative_transport [IsMulCommutative (A ≃ₐ[K] A)] :
    IsMulCommutative (B ≃ₐ[K'] B) :=
  ⟨⟨fun σ τ => by
    obtain ⟨σ', rfl⟩ := (galTransport e f hf).surjective σ
    obtain ⟨τ', rfl⟩ := (galTransport e f hf).surjective τ
    rw [← map_mul, ← map_mul, mul_comm' σ' τ']⟩⟩
include e f hf in
theorem isGalois_transport [IsGalois K A] : IsGalois K' B :=
  IsGalois.of_equiv_equiv (comp_algebraMap_transport e f hf)
include e f hf in
theorem isAbelianGalois_transport [IsAbelianGalois K A] : IsAbelianGalois K' B :=
  have := isGalois_transport e f hf
  { toIsMulCommutative := isMulCommutative_transport e f hf }
end Semilinear
section IntermediateFieldTransport
variable {K K' Ω Ω' : Type*} [Field K] [Field K'] [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra K' Ω']
  (e : K ≃+* K') (ε : Ω ≃+* Ω') (hε : ∀ x : K, ε (algebraMap K Ω x) = algebraMap K' Ω' (e x))
def transportField (M : IntermediateField K Ω) : IntermediateField K' Ω' :=
  (M.toSubfield.map (ε : Ω →+* Ω')).toIntermediateField fun x =>
    ⟨algebraMap K Ω (e.symm x), M.algebraMap_mem _, by
      change ε (algebraMap K Ω (e.symm x)) = _
      rw [hε, e.apply_symm_apply]⟩
theorem mem_transportField {M : IntermediateField K Ω} {y : Ω'} :
    y ∈ transportField e ε hε M ↔ ε.symm y ∈ M := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ε.symm (ε x) ∈ M
    rw [RingEquiv.symm_apply_apply]
    exact hx
  · intro h
    exact ⟨_, h, ε.apply_symm_apply y⟩
theorem apply_mem_transportField {M : IntermediateField K Ω} {x : Ω} :
    ε x ∈ transportField e ε hε M ↔ x ∈ M := by
  rw [mem_transportField, RingEquiv.symm_apply_apply]
def transportFieldEquiv (M : IntermediateField K Ω) : M ≃+* transportField e ε hε M where
  toFun x := ⟨ε x, (apply_mem_transportField e ε hε).2 x.2⟩
  invFun y := ⟨ε.symm y, (mem_transportField e ε hε).1 y.2⟩
  left_inv _ := Subtype.ext (ε.symm_apply_apply _)
  right_inv _ := Subtype.ext (ε.apply_symm_apply _)
  map_mul' _ _ := Subtype.ext (map_mul ε _ _)
  map_add' _ _ := Subtype.ext (map_add ε _ _)
@[simp]
theorem coe_transportFieldEquiv (M : IntermediateField K Ω) (x : M) :
    (transportFieldEquiv e ε hε M x : Ω') = ε x :=
  rfl
theorem transportFieldEquiv_algebraMap (M : IntermediateField K Ω) (x : K) :
    transportFieldEquiv e ε hε M (algebraMap K M x) = algebraMap K' (transportField e ε hε M) (e x) :=
  Subtype.ext (hε x)
theorem isAbelianGalois_transportField (M : IntermediateField K Ω) [IsAbelianGalois K M] :
    IsAbelianGalois K' (transportField e ε hε M) :=
  isAbelianGalois_transport e (transportFieldEquiv e ε hε M) (transportFieldEquiv_algebraMap e ε hε M)
variable [IsGalois K Ω] [IsGalois K' Ω']
include hε in
theorem apply_mem_maximalAbelianExtension {y : Ω} (hy : y ∈ maximalAbelianExtension K Ω) :
    ε y ∈ maximalAbelianExtension K' Ω' := by
  obtain ⟨L, _, _, hyL⟩ := exists_finite_abelian_mem hy
  have := isAbelianGalois_transportField e ε hε L
  exact le_maximalAbelianExtension _ ((apply_mem_transportField e ε hε).2 hyL)
include hε in

theorem mem_maximalAbelianExtension_transport_iff {y : Ω} :
    ε y ∈ maximalAbelianExtension K' Ω' ↔ y ∈ maximalAbelianExtension K Ω := by
  refine ⟨fun h => ?_, apply_mem_maximalAbelianExtension e ε hε⟩
  have := apply_mem_maximalAbelianExtension e.symm ε.symm (symm_algebraMap_transport e ε hε) h
  rwa [RingEquiv.symm_apply_apply] at this
theorem transportField_maximalAbelianExtension :
    transportField e ε hε (maximalAbelianExtension K Ω) = maximalAbelianExtension K' Ω' := by
  ext y
  rw [mem_transportField, ← mem_maximalAbelianExtension_transport_iff e ε hε, RingEquiv.apply_symm_apply]
def maximalAbelianExtensionTransport :
    maximalAbelianExtension K Ω ≃+* maximalAbelianExtension K' Ω' :=
  (transportFieldEquiv e ε hε _).trans
    (IntermediateField.equivOfEq (transportField_maximalAbelianExtension e ε hε)).toRingEquiv
@[simp]
theorem coe_maximalAbelianExtensionTransport (y : maximalAbelianExtension K Ω) :
    (maximalAbelianExtensionTransport e ε hε y : Ω') = ε y :=
  rfl
theorem maximalAbelianExtensionTransport_algebraMap (x : K) :
    maximalAbelianExtensionTransport e ε hε (algebraMap K _ x) = algebraMap K' _ (e x) :=
  Subtype.ext (hε x)
end IntermediateFieldTransport
section Valuation
variable {K K' : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
  (e : K ≃+* K') (he : ∀ x y : K, e x ≤ᵥ e y ↔ x ≤ᵥ y)
omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [TopologicalSpace K']
  [IsNonarchimedeanLocalField K'] in
include he in
theorem apply_mem_integer_iff (x : K) : e x ∈ 𝒪[K'] ↔ x ∈ 𝒪[K] := by
  rw [Valuation.mem_integer_iff, Valuation.mem_integer_iff, ← (valuation K').vle_one_iff,
    ← (valuation K).vle_one_iff, ← map_one e, he]
def integerEquivOfVle : 𝒪[K] ≃+* 𝒪[K'] where
  toFun x := ⟨e x, (apply_mem_integer_iff e he x).2 x.2⟩
  invFun y := ⟨e.symm y, by rw [← apply_mem_integer_iff e he, RingEquiv.apply_symm_apply]; exact y.2⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)
  map_mul' _ _ := Subtype.ext (map_mul e _ _)
  map_add' _ _ := Subtype.ext (map_add e _ _)
def residueFieldEquivOfVle : 𝓀[K] ≃+* 𝓀[K'] :=
  IsLocalRing.ResidueField.mapEquiv (integerEquivOfVle e he)
end Valuation
section Main
variable {K K' : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
  {Ω Ω' : Type*} [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra K' Ω'] [IsSepClosure K Ω]
  [IsSepClosure K' Ω']
  (e : K ≃+* K') (he : ∀ x y : K, e x ≤ᵥ e y ↔ x ≤ᵥ y)
  (ε : Ω ≃+* Ω') (hε : ∀ x : K, ε (algebraMap K Ω x) = algebraMap K' Ω' (e x))
variable (K Ω) in

def transportedArtinMap :
    K'ˣ →* (maximalAbelianExtension K' Ω' ≃ₐ[K'] maximalAbelianExtension K' Ω') :=
  (galTransport e (maximalAbelianExtensionTransport e ε hε)
    (maximalAbelianExtensionTransport_algebraMap e ε hε)).toMonoidHom.comp
      ((localArtinMap K Ω).comp (Units.map e.symm.toRingHom.toMonoidHom))
end Main
section Corollaries
variable {K K' : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
variable {Ω Ω' : Type*} [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra K' Ω'] [IsSepClosure K Ω]
  [IsSepClosure K' Ω']
variable [Algebra K Ω'] [IsSepClosure K Ω']
end Corollaries
end GroundTheory.LocalField


