-- Prove2me | Definitions.hex_2f.hex_ee.Def_GroundTheory_LocalFields_LubinTateUnramified
-- name    : GroundTheory_LocalFields_LubinTateUnramified
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T13:12:54.09213+00:00
-- url     : https://prove2.me/theorems/2fee0b89-e84b-527a-be43-9e9703504af3
-- title:
--   Lubin Tate Unramified
-- statement:
--   Definitions and structural lemmas for Lubin Tate Unramified, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateUnramified.lean

import Mathlib
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_a7.hex_cb.Def_GroundTheory_LocalFields_MaximalUnramified
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_8f.hex_cd.Thm_GroundTheory_LocalField_FormalGroup_ramificationIndex_lubinTateField
import Theorems.hex_a7.hex_ef.Thm_GroundTheory_LocalField_IsUnramifiedSubextension_isGalois
import Theorems.hex_f8.hex_4e.Thm_GroundTheory_LocalField_IsUnramifiedSubextension_ramificationIndex_eq_one
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_d1.hex_a9.Thm_GroundTheory_LocalField_ramificationIndex_mul_residueDegree
import Theorems.hex_7c.hex_99.Thm_GroundTheory_LocalField_ramificationIndex_pos
import Theorems.hex_2e.hex_9f.Thm_GroundTheory_LocalField_ramificationIndex_tower
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_2d.hex_b8.Thm_GroundTheory_LocalField_residueDegree_pos
import Theorems.hex_b3.hex_0e.Thm_GroundTheory_LocalField_residueDegree_tower
import Theorems.hex_20.hex_40.Thm_GroundTheory_LocalField_restrictAut_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_17.hex_b3.Thm_GroundTheory_LocalField_valuativeExtension_algHom
import Theorems.hex_ed.hex_58.Thm_GroundTheory_LocalField_zpowers_frobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.Abstract.cosetConj_mk
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.maximalUnramifiedExtensionGaloisEquiv_apply
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply


set_option autoImplicit false
noncomputable section
open IntermediateField Topology Filter
namespace GroundTheory.LocalField
open ValuativeRel
section Sup
variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
theorem algEquiv_ext_sup {F₁ F₂ : IntermediateField K Ω} [Normal K F₁] [Normal K F₂]
    {σ σ' : (F₁ ⊔ F₂ : IntermediateField K Ω) ≃ₐ[K] (F₁ ⊔ F₂ : IntermediateField K Ω)}
    (h₁ : restrictAut le_sup_left σ = restrictAut le_sup_left σ')
    (h₂ : restrictAut le_sup_right σ = restrictAut le_sup_right σ') : σ = σ' := by
  have key : ((F₁ ⊔ F₂ : IntermediateField K Ω).val.comp σ.toAlgHom) =
      ((F₁ ⊔ F₂ : IntermediateField K Ω).val.comp σ'.toAlgHom) := by
    refine algHom_ext_of_eq_adjoin K (sup_def F₁ F₂) fun x hx => ?_
    rcases hx with hx | hx
    · have := congrArg (fun τ : F₁ ≃ₐ[K] F₁ => ((τ ⟨x, hx⟩ : F₁) : Ω)) h₁
      simp only [restrictAut_apply] at this
      exact this
    · have := congrArg (fun τ : F₂ ≃ₐ[K] F₂ => ((τ ⟨x, hx⟩ : F₂) : Ω)) h₂
      simp only [restrictAut_apply] at this
      exact this
  exact AlgEquiv.ext fun x => Subtype.ext (congrArg (fun φ => φ x) key)
end Sup
section Tower
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
theorem ramificationIndex_dvd_of_le {F E : IntermediateField K Ω} [FiniteDimensional K F]
    [FiniteDimensional K E] (h : F ≤ E) : ramificationIndex K F ∣ ramificationIndex K E := by
  let : Algebra F E := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : ValuativeExtension F E := valuativeExtension_algHom (K := K) (IntermediateField.inclusion h)
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite K F E
  exact Dvd.intro _ (ramificationIndex_tower K F E).symm
theorem residueDegree_dvd_of_le {F E : IntermediateField K Ω} [FiniteDimensional K F]
    [FiniteDimensional K E] (h : F ≤ E) : residueDegree K F ∣ residueDegree K E := by
  let : Algebra F E := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : ValuativeExtension F E := valuativeExtension_algHom (K := K) (IntermediateField.inclusion h)
  exact Dvd.intro _ (residueDegree_tower K F E).symm
end Tower
namespace FormalGroup
section Unramified
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [IsSepClosed Ω]
variable {π : 𝒪[K]} (hπ : Irreducible π) {f : PowerSeries 𝒪[K]}
instance isGalois_sup (E₁ E₂ : IntermediateField K Ω) [IsGalois K E₁] [IsGalois K E₂] :
    IsGalois K (E₁ ⊔ E₂ : IntermediateField K Ω) :=
  isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
variable (hf : IsLubinTateSeries π f) {n : ℕ} (hn : 0 < n) {E : IntermediateField K Ω}
  (hE : IsUnramifiedSubextension E)
include hE hn in

theorem bijective_restrictAut_prod :
    haveI := hE.isGalois
    Function.Bijective ((restrictAut (le_sup_left (a := lubinTateField Ω hπ hf n) (b := E))).prod
      (restrictAut (le_sup_right (a := lubinTateField Ω hπ hf n) (b := E)))) := by
  have := hE.1
  have := hE.isGalois
  set M := lubinTateField Ω hπ hf n ⊔ E
  set Φ := (restrictAut (le_sup_left (a := lubinTateField Ω hπ hf n) (b := E))).prod
    (restrictAut (le_sup_right (a := lubinTateField Ω hπ hf n) (b := E)))
  have hinj : Function.Injective Φ := fun σ σ' h =>
    algEquiv_ext_sup (congrArg Prod.fst h) (congrArg Prod.snd h)
  refine hinj.bijective_of_nat_card_le ?_
  rw [Nat.card_prod, IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank,
    IsGalois.card_aut_eq_finrank]
  have he := ramificationIndex_dvd_of_le (le_sup_left (a := lubinTateField Ω hπ hf n) (b := E))
  have hf' := residueDegree_dvd_of_le (le_sup_right (a := lubinTateField Ω hπ hf n) (b := E))
  rw [ramificationIndex_lubinTateField hπ hf hn] at he
  rw [residueDegree_eq_finrank_of_unramified K E hE.ramificationIndex_eq_one] at hf'
  rw [← ramificationIndex_mul_residueDegree K M]
  exact Nat.mul_le_mul (Nat.le_of_dvd (ramificationIndex_pos K M) he)
    (Nat.le_of_dvd (residueDegree_pos K M) hf')
variable [FiniteDimensional K E] {m : ℕ} (hEm : Module.finrank K E = m)
omit [IsSepClosed Ω] in
include hE hEm in

theorem frobenius_generates :
    (∀ σ : E ≃ₐ[K] E, σ ∈ Subgroup.zpowers (frobenius K E hE.ramificationIndex_eq_one)) ∧
      Nat.card (E ≃ₐ[K] E) = m := by
  refine ⟨fun σ => ?_, ?_⟩
  · rw [zpowers_frobenius]
    exact Subgroup.mem_top σ
  · rw [card_algEquiv_of_unramified K E hE.ramificationIndex_eq_one, hEm]
def lubinTateUnramifiedGalEquiv :
    ((lubinTateField Ω hπ hf n ⊔ E : IntermediateField K Ω) ≃ₐ[K]
        (lubinTateField Ω hπ hf n ⊔ E : IntermediateField K Ω)) ≃*
      (𝒪[K] ⧸ Ideal.span {π ^ n})ˣ × Multiplicative (ZMod m) :=
  haveI := hE.isGalois
  (MulEquiv.ofBijective _ (bijective_restrictAut_prod hπ hf hn hE)).trans
    (MulEquiv.prodCongr (lubinTateGalEquiv hπ hf n)
      (zmodMulEquivOfGenerator (frobenius_generates hE hEm).1
        (frobenius_generates hE hEm).2).symm)
end Unramified
end FormalGroup
end GroundTheory.LocalField


