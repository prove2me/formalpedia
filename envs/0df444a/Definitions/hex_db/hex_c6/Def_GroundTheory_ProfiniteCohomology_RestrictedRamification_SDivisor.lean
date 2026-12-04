-- Prove2me | Definitions.hex_db.hex_c6.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SDivisor
-- name    : GroundTheory_ProfiniteCohomology_RestrictedRamification_SDivisor
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T12:45:39.798473+00:00
-- url     : https://prove2.me/theorems/dbc6d0c7-ac03-5a0f-a7a3-85971ff5dc51
-- title:
--   SDivisor
-- statement:
--   Definitions and structural lemmas for SDivisor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SDivisor.lean

import Mathlib
import Definitions.hex_01.hex_56.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnits
import Definitions.hex_de.hex_c5.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SPicDefs
import Definitions.hex_d6.hex_20.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ValuationTransport
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_bc.hex_f0.Thm_GroundTheory_ProfCoh_isUnramifiedAt_tower_iff
import Theorems.hex_a1.hex_b4.Thm_GroundTheory_ProfCoh_isUnramifiedOutside_iff_le_maxUnramifiedOutside
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_22.hex_91.Thm_GroundTheory_ProfCoh_liesOver_iff_eq_underPlace
import Theorems.hex_a5.hex_07.Thm_GroundTheory_ProfCoh_map_inclusion_mem_sUnitsMax_iff
import Theorems.hex_cf.hex_dd.Thm_GroundTheory_ProfCoh_mem_placesOver_iff
import Theorems.hex_06.hex_5a.Thm_GroundTheory_ProfCoh_mem_sUnitsOf_iff_mem_unit
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_1b.hex_72.Thm_GroundTheory_ProfCoh_sUnitsInvariantsEquiv_apply
import Theorems.hex_1d.hex_b9.Thm_GroundTheory_ProfCoh_unitsInflationCochains_f_hom_apply
import Theorems.hex_b3.hex_24.Thm_GroundTheory_ProfCoh_unitsRestrictHom_hom_apply
import Theorems.hex_43.hex_f0.Thm_GroundTheory_ProfCoh_valuation_algebraMap_of_isUnramifiedAt
import Theorems.hex_e1.hex_7f.Thm_GroundTheory_ProfCoh_valuation_smulPlace_apply
import Theorems.hex_3f.hex_e1.Thm_P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
import Theorems.hex_f0.hex_95.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
import Theorems.hex_d3.hex_1d.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.indSES_obj_g
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingLeft_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingRight_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.openNormalSubgroupEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.sUnitsInvariantsEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.unitsInflationCochains_f_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsRestrictHom_hom_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped Pointwise
universe u
section Tower
variable {F : Type u} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra F K]
  [Algebra F L] [Algebra K L] [IsScalarTower F K L]
omit [NumberField F] [NumberField L] in

theorem exists_underPlace_eq (v : HeightOneSpectrum (𝓞 F)) :
    ∃ w : HeightOneSpectrum (𝓞 L), underPlace (F := F) w = v := by
  obtain ⟨⟨Q, hQ, hQv⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 L)))
  exact ⟨⟨Q, hQ, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩,
    (liesOver_iff_eq_underPlace.1 hQv).symm⟩
omit [NumberField F] [NumberField K] [NumberField L] in

theorem underPlace_underPlace (W : HeightOneSpectrum (𝓞 L)) :
    underPlace (F := F) (underPlace (F := K) W) = underPlace (F := F) W :=
  HeightOneSpectrum.ext (Ideal.under_under (A := 𝓞 F) (B := 𝓞 K) W.asIdeal)
theorem valuation_algebraMap_underPlace (W : HeightOneSpectrum (𝓞 L))
    (hW : Algebra.IsUnramifiedAt (𝓞 F) W.asIdeal) (y : K) :
    W.valuation L (algebraMap K L y) = (underPlace (F := K) W).valuation K y := by
  have hu := ((isUnramifiedAt_tower_iff (F := F) (L := K) W.asIdeal).1 hW).2
  exact valuation_algebraMap_of_isUnramifiedAt (underPlace (F := K) W) W y
end Tower
section Field
variable {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
def IsSInvariant (x : (maxUnramifiedOutside F Ω S)ˣ) : Prop :=
  ∀ σ : galUnramifiedOutside F Ω S, galUnitsHom F _ σ x * x⁻¹ ∈ sUnitsMax F Ω S
def IsOrdAbove (v : HeightOneSpectrum (𝓞 F)) (x : (maxUnramifiedOutside F Ω S)ˣ) (m : ℤ) : Prop :=
  ∃ (E : IntermediateField F Ω) (_ : FiniteDimensional F E) (_ : E ≤ maxUnramifiedOutside F Ω S)
    (hx : ((x : maxUnramifiedOutside F Ω S) : Ω) ∈ E),
    letI := NumberField.of_module_finite F E
    ∃ w : HeightOneSpectrum (𝓞 E), underPlace (F := F) w = v ∧
      w.valuation E ⟨_, hx⟩ = WithZero.exp (-m)
variable [IsGalois F Ω]
theorem exists_isOrdAbove (v : HeightOneSpectrum (𝓞 F)) (x : (maxUnramifiedOutside F Ω S)ˣ) :
    ∃ m, IsOrdAbove S v x m := by
  obtain ⟨E, hf, hu, hx⟩ :=
    (mem_maxUnramifiedOutside_iff S).1 (x : maxUnramifiedOutside F Ω S).2
  have := NumberField.of_module_finite F E
  obtain ⟨w, hw⟩ := exists_underPlace_eq (L := E) v
  have h0 : w.valuation E ⟨_, hx⟩ ≠ 0 := by
    rw [Ne, map_eq_zero]
    intro h
    apply x.ne_zero
    apply Subtype.ext
    have := congrArg Subtype.val h
    simp at this
  refine ⟨-WithZero.log (w.valuation E ⟨_, hx⟩), E, hf, le_maxUnramifiedOutside S hu, hx, w, hw, ?_⟩
  rw [neg_neg, WithZero.exp_log h0]
end Field
section Galois
variable {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
theorem exists_galUnramifiedOutside_restrict {M : IntermediateField F Ω} [Normal F M]
    (hMle : M ≤ maxUnramifiedOutside F Ω S) (τ : Gal(M/F)) :
    ∃ ρ : galUnramifiedOutside F Ω S, ∀ y : M,
      ((ρ ⟨y, hMle y.2⟩ : maxUnramifiedOutside F Ω S) : Ω) = ((τ y : M) : Ω) := by
  refine ⟨(τ.liftNormal Ω).restrictNormal (maxUnramifiedOutside F Ω S), fun y => ?_⟩
  have h1 := AlgEquiv.restrictNormal_commutes (τ.liftNormal Ω) (maxUnramifiedOutside F Ω S)
    ⟨y, hMle y.2⟩
  have h2 := AlgEquiv.liftNormal_commutes τ Ω y
  exact h1.trans h2
theorem valuation_eq_of_isSInvariant {M : IntermediateField F Ω} [FiniteDimensional F M]
    [IsGalois F M] [NumberField M] (hMle : M ≤ maxUnramifiedOutside F Ω S)
    {x : (maxUnramifiedOutside F Ω S)ˣ} (hx : IsSInvariant S x)
    (hxM : ((x : maxUnramifiedOutside F Ω S) : Ω) ∈ M) (W W' : HeightOneSpectrum (𝓞 M))
    (hWW' : underPlace (F := F) W = underPlace (F := F) W')
    (hWS : underPlace (F := F) W ∉ S) :
    W.valuation M ⟨_, hxM⟩ = W'.valuation M ⟨_, hxM⟩ := by
  have : IsGaloisGroup Gal(M/F) (𝓞 F) (𝓞 M) := IsGaloisGroup.of_isFractionRing _ _ _ F M
  have : W'.asIdeal.LiesOver (underPlace (F := F) W).asIdeal := by
    rw [hWW']
    infer_instance
  obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (underPlace (F := F) W).asIdeal
    W.asIdeal W'.asIdeal Gal(M/F)
  have hW' : W' = smulPlace σ W := HeightOneSpectrum.ext hσ.symm
  rw [hW', valuation_smulPlace_apply]
  set y : M := ⟨_, hxM⟩ with hy
  have hy0 : y ≠ 0 := by
    intro h
    apply x.ne_zero
    apply Subtype.ext
    have := congrArg Subtype.val h
    simp [hy] at this
  obtain ⟨ρ, hρ⟩ := exists_galUnramifiedOutside_restrict S hMle σ⁻¹
  have hyu : (σ⁻¹ y / y : M) ≠ 0 := div_ne_zero ((map_ne_zero _).2 hy0) hy0
  let u : Mˣ := Units.mk0 _ hyu
  have hmap : Units.map (IntermediateField.inclusion hMle : M →* maxUnramifiedOutside F Ω S) u =
      galUnitsHom F _ ρ x * x⁻¹ := by
    apply Units.ext
    apply Subtype.ext
    have h1 := hρ y
    simp only [Units.coe_map, Units.val_mk0, MonoidHom.coe_coe, Units.val_mul,
      coe_galUnitsHom_apply, Units.val_inv_eq_inv_val, IntermediateField.coe_mul,
      IntermediateField.coe_inv, u]
    rw [IntermediateField.coe_inclusion, IntermediateField.coe_div, div_eq_mul_inv]
    congr 1
    exact h1.symm
  have hu : u ∈ sUnitsOf S M := by
    rw [← map_inclusion_mem_sUnitsMax_iff F Ω S hMle, hmap]
    exact hx ρ
  have hu1 := (mem_sUnitsOf_iff_mem_unit S).1 hu W (fun h => hWS (mem_placesOver_iff.1 h))
  have hu1' : W.valuation M (σ⁻¹ y / y) = 1 := hu1
  rw [map_div₀, div_eq_one_iff_eq ((map_ne_zero _).2 hy0)] at hu1'
  exact hu1'.symm
end Galois
section Ord
variable {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
omit [IsGalois F Ω] in
theorem finiteDimensional_of_numberField (E : IntermediateField F Ω) [NumberField E] :
    FiniteDimensional F E :=
  Module.Finite.of_restrictScalars_finite ℚ F E
theorem exists_place_valuation_eq_of_le {E M : IntermediateField F Ω} [NumberField E]
    [NumberField M] (hEM : E ≤ M) (hMle : M ≤ maxUnramifiedOutside F Ω S)
    (w : HeightOneSpectrum (𝓞 E)) (hwS : underPlace (F := F) w ∉ S) :
    ∃ W : HeightOneSpectrum (𝓞 M), underPlace (F := F) W = underPlace (F := F) w ∧
      ∀ y : E, W.valuation M ⟨y, hEM y.2⟩ = w.valuation E y := by
  have := finiteDimensional_of_numberField M
  let _ : Algebra E M := (IntermediateField.inclusion hEM).toAlgebra
  have : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hMu : IsUnramifiedOutside S M :=
    (isUnramifiedOutside_iff_le_maxUnramifiedOutside S).2 hMle
  obtain ⟨W, hW⟩ := exists_underPlace_eq (F := E) (L := M) w
  have hWF : underPlace (F := F) W = underPlace (F := F) w := by
    rw [← hW, underPlace_underPlace]
  refine ⟨W, hWF, fun y => ?_⟩
  have hun : Algebra.IsUnramifiedAt (𝓞 F) W.asIdeal :=
    hMu (underPlace (F := F) W) (hWF ▸ hwS) W.asIdeal inferInstance inferInstance
  have := valuation_algebraMap_underPlace (F := F) W hun y
  rw [hW] at this
  exact this
theorem IsOrdAbove.unique {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S)
    {x : (maxUnramifiedOutside F Ω S)ˣ} (hx : IsSInvariant S x) {m m' : ℤ}
    (h : IsOrdAbove S v x m) (h' : IsOrdAbove S v x m') : m = m' := by
  obtain ⟨E, hEf, hEle, hxE, hh⟩ := h
  obtain ⟨E', hE'f, hE'le, hxE', hh'⟩ := h'
  have := NumberField.of_module_finite F E
  have := NumberField.of_module_finite F E'
  obtain ⟨w, hw, hwx⟩ := hh
  obtain ⟨w', hw', hw'x⟩ := hh'
  let M : IntermediateField F Ω := IntermediateField.normalClosure F ↥(E ⊔ E') Ω
  have hMle : M ≤ maxUnramifiedOutside F Ω S :=
    (IntermediateField.normalClosure_le_iff_of_normal (K₂ := maxUnramifiedOutside F Ω S)).2 (sup_le hEle hE'le)
  have hEM : E ≤ M := le_sup_left.trans (IntermediateField.le_normalClosure _)
  have hE'M : E' ≤ M := le_sup_right.trans (IntermediateField.le_normalClosure _)
  have : FiniteDimensional F M := inferInstance
  have : IsGalois F M := ⟨⟩
  have := NumberField.of_module_finite F M
  obtain ⟨W, hW, hWx⟩ := exists_place_valuation_eq_of_le S hEM hMle w (hw ▸ hv)
  obtain ⟨W', hW', hW'x⟩ := exists_place_valuation_eq_of_le S hE'M hMle w' (hw' ▸ hv)
  have e1 := hWx ⟨_, hxE⟩
  have e2 := hW'x ⟨_, hxE'⟩
  have e3 := valuation_eq_of_isSInvariant S hMle hx (hEM hxE) W W' (by rw [hW, hW', hw, hw'])
    (by rw [hW, hw]; exact hv)
  have : WithZero.exp (-m) = WithZero.exp (-m') := by
    rw [← hwx, ← hw'x, ← e1, ← e2]
    exact e3
  simpa using this
noncomputable def ordAbove (v : HeightOneSpectrum (𝓞 F)) (x : (maxUnramifiedOutside F Ω S)ˣ) : ℤ :=
  (exists_isOrdAbove S v x).choose
theorem isOrdAbove_ordAbove (v : HeightOneSpectrum (𝓞 F)) (x : (maxUnramifiedOutside F Ω S)ˣ) :
    IsOrdAbove S v x (ordAbove S v x) :=
  (exists_isOrdAbove S v x).choose_spec
theorem ordAbove_eq_of_isOrdAbove {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S)
    {x : (maxUnramifiedOutside F Ω S)ˣ} (hx : IsSInvariant S x) {m : ℤ}
    (h : IsOrdAbove S v x m) : ordAbove S v x = m :=
  IsOrdAbove.unique S hv hx (isOrdAbove_ordAbove S v x) h
theorem valuation_eq_exp_ordAbove {x : (maxUnramifiedOutside F Ω S)ˣ} (hx : IsSInvariant S x)
    {E : IntermediateField F Ω} [NumberField E] (hEle : E ≤ maxUnramifiedOutside F Ω S)
    (hxE : ((x : maxUnramifiedOutside F Ω S) : Ω) ∈ E) (w : HeightOneSpectrum (𝓞 E))
    (hwS : underPlace (F := F) w ∉ S) :
    w.valuation E ⟨_, hxE⟩ = WithZero.exp (-ordAbove S (underPlace (F := F) w) x) := by
  have h0 : w.valuation E ⟨_, hxE⟩ ≠ 0 := by
    rw [Ne, map_eq_zero]
    intro h
    apply x.ne_zero
    apply Subtype.ext
    have := congrArg Subtype.val h
    simp at this
  have hE := finiteDimensional_of_numberField E
  have hw : IsOrdAbove S (underPlace (F := F) w) x (-WithZero.log (w.valuation E ⟨_, hxE⟩)) :=
    ⟨E, hE, hEle, hxE, w, rfl, by rw [neg_neg, WithZero.exp_log h0]⟩
  rw [ordAbove_eq_of_isOrdAbove S hwS hx hw, neg_neg, WithZero.exp_log h0]
end Ord
section Div
variable {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
omit [NumberField F] [IsGalois F Ω] in
theorem galUnitsHom_mul_inv_eq (σ : galUnramifiedOutside F Ω S) (x y : (maxUnramifiedOutside F Ω S)ˣ) :
    galUnitsHom F _ σ (x * y) * (x * y)⁻¹ = (galUnitsHom F _ σ x * x⁻¹) * (galUnitsHom F _ σ y * y⁻¹) := by
  rw [map_mul, mul_inv]
  ac_rfl
variable (Ω) in

def sInvariantSubgroup : Subgroup (maxUnramifiedOutside F Ω S)ˣ where
  carrier := {x | IsSInvariant S x}
  mul_mem' {x y} hx hy σ := by
    rw [galUnitsHom_mul_inv_eq]
    exact mul_mem (hx σ) (hy σ)
  one_mem' σ := by
    rw [map_one, inv_one, mul_one]
    exact one_mem _
  inv_mem' {x} hx σ := by
    have : galUnitsHom F _ σ x⁻¹ * x⁻¹⁻¹ = (galUnitsHom F _ σ x * x⁻¹)⁻¹ := by
      rw [map_inv, inv_inv, mul_inv, inv_inv, mul_comm]
    rw [this]
    exact inv_mem (hx σ)
omit [IsGalois F Ω] in

theorem map_algebraMap_mem_sInvariantSubgroup (a : Fˣ) :
    Units.map (algebraMap F (maxUnramifiedOutside F Ω S) : F →* _) a ∈ sInvariantSubgroup Ω S := by
  intro σ
  have : galUnitsHom F _ σ (Units.map (algebraMap F (maxUnramifiedOutside F Ω S) : F →* _) a) =
      Units.map (algebraMap F (maxUnramifiedOutside F Ω S) : F →* _) a :=
    Units.ext (σ.commutes _)
  rw [this, mul_inv_cancel]
  exact one_mem _
theorem exists_numberField_mem (x : (maxUnramifiedOutside F Ω S)ˣ) :
    ∃ E : IntermediateField F Ω, NumberField E ∧ E ≤ maxUnramifiedOutside F Ω S ∧
      ((x : maxUnramifiedOutside F Ω S) : Ω) ∈ E := by
  obtain ⟨E, hf, hu, hx⟩ :=
    (mem_maxUnramifiedOutside_iff S).1 (x : maxUnramifiedOutside F Ω S).2
  exact ⟨E, NumberField.of_module_finite F E, le_maxUnramifiedOutside S hu, hx⟩
theorem finite_ordAbove_ne_zero {x : (maxUnramifiedOutside F Ω S)ˣ} (hx : IsSInvariant S x) :
    {v : HeightOneSpectrum (𝓞 F) | v ∉ S ∧ ordAbove S v x ≠ 0}.Finite := by
  obtain ⟨E, hE, hEle, hxE⟩ := exists_numberField_mem S x
  have hx0 : (⟨_, hxE⟩ : E) ≠ 0 := by
    intro h
    apply x.ne_zero
    apply Subtype.ext
    have := congrArg Subtype.val h
    simp at this
  refine ((finite_ordAt_ne_zero (Units.mk0 _ hx0)).image (underPlace (F := F))).subset ?_
  rintro v ⟨hv, hvo⟩
  obtain ⟨w, hw⟩ := exists_underPlace_eq (L := E) v
  refine ⟨w, ?_, hw⟩
  intro h0
  apply hvo
  have h1 := valuation_eq_exp_ordAbove S hx hEle hxE w (hw ▸ hv)
  have h2 := (ordAt_eq_zero_iff w _).1 h0
  rw [Units.val_mk0] at h2
  rw [h2, hw] at h1
  have := congrArg WithZero.log h1
  simpa using this.symm
theorem ordAbove_one {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S) :
    ordAbove S v (1 : (maxUnramifiedOutside F Ω S)ˣ) = 0 := by
  refine ordAbove_eq_of_isOrdAbove S hv (one_mem (sInvariantSubgroup Ω S)) ?_
  obtain ⟨E, hE, hEle, hxE⟩ := exists_numberField_mem S (1 : (maxUnramifiedOutside F Ω S)ˣ)
  obtain ⟨w, hw⟩ := exists_underPlace_eq (L := E) v
  refine ⟨E, finiteDimensional_of_numberField E, hEle, hxE, w, hw, ?_⟩
  have : (⟨_, hxE⟩ : E) = 1 := Subtype.ext (by simp)
  rw [this, map_one, neg_zero, WithZero.exp_zero]
theorem ordAbove_mul {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S)
    {x y : (maxUnramifiedOutside F Ω S)ˣ} (hx : IsSInvariant S x) (hy : IsSInvariant S y) :
    ordAbove S v (x * y) = ordAbove S v x + ordAbove S v y := by
  obtain ⟨E, hE, hEle, hxE⟩ := exists_numberField_mem S x
  obtain ⟨E', hE', hE'le, hyE'⟩ := exists_numberField_mem S y
  have : FiniteDimensional F E := finiteDimensional_of_numberField E
  have : FiniteDimensional F E' := finiteDimensional_of_numberField E'
  have := NumberField.of_module_finite F ↥(E ⊔ E')
  have hle := sup_le hEle hE'le
  have hxE'' : ((x : maxUnramifiedOutside F Ω S) : Ω) ∈ E ⊔ E' :=
    le_sup_left (α := IntermediateField F Ω) hxE
  have hyE'' : ((y : maxUnramifiedOutside F Ω S) : Ω) ∈ E ⊔ E' :=
    le_sup_right (α := IntermediateField F Ω) hyE'
  have hxy : (((x * y : (maxUnramifiedOutside F Ω S)ˣ) : maxUnramifiedOutside F Ω S) : Ω) ∈
      E ⊔ E' := by
    simp only [Units.val_mul, IntermediateField.coe_mul]
    exact mul_mem hxE'' hyE''
  obtain ⟨w, hw⟩ := exists_underPlace_eq (L := ↥(E ⊔ E')) v
  have hxy' : IsSInvariant S (x * y) := (mul_mem hx hy : x * y ∈ sInvariantSubgroup Ω S)
  have h1 := valuation_eq_exp_ordAbove S hxy' hle hxy w (hw ▸ hv)
  have h2 := valuation_eq_exp_ordAbove S hx hle hxE'' w (hw ▸ hv)
  have h3 := valuation_eq_exp_ordAbove S hy hle hyE'' w (hw ▸ hv)
  have hmul : (⟨_, hxy⟩ : ↥(E ⊔ E')) = ⟨_, hxE''⟩ * ⟨_, hyE''⟩ := Subtype.ext (by simp)
  rw [hmul, map_mul, h2, h3, hw, ← WithZero.exp_add] at h1
  have := congrArg WithZero.log h1
  simp only [WithZero.log_exp] at this
  omega
noncomputable def divAbove : Additive (sInvariantSubgroup Ω S) →+ sDivisor S where
  toFun x := Finsupp.ofSupportFinite
    (fun v => ordAbove S v.1 ((Additive.toMul x : sInvariantSubgroup Ω S) : (maxUnramifiedOutside F Ω S)ˣ))
    (((finite_ordAbove_ne_zero S (Additive.toMul x).2).preimage Subtype.val_injective.injOn).subset
      fun v hv => ⟨v.2, Function.mem_support.1 hv⟩)
  map_zero' := by
    ext v
    exact ordAbove_one S v.2
  map_add' x y := by
    ext v
    exact ordAbove_mul S v.2 (Additive.toMul x).2 (Additive.toMul y).2
end Div
section Descent
variable {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
end Descent
section Capitulation
variable {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
  [IsSepClosed Ω]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
end Capitulation
end GroundTheory.ProfCoh


