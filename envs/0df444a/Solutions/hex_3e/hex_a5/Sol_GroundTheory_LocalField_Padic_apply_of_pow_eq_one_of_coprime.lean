-- Prove2me | solution 1 for GroundTheory.LocalField.Padic.apply_of_pow_eq_one_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:44:41.087578+00:00
-- url     : https://prove2.me/submissions/3453b9eb-a5b1-466e-a5e8-4fdd1b7aad80

import Mathlib
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Definitions.hex_8d.hex_5a.Def_GroundTheory_LocalFields_ExplicitQp
import Theorems.hex_df.hex_6c.Thm_GroundTheory_LocalField_Padic_frobenius_zpow_apply_of_pow_eq_one
import Theorems.hex_b2.hex_ec.Thm_GroundTheory_LocalField_Padic_ord_eq_of_eq_mul_zpow
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_8c.hex_8a.Thm_GroundTheory_LocalField_Abstract_coe_conjHom
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_52.hex_33.Thm_GroundTheory_LocalField_Abstract_limitConj_mk
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_94.hex_4e.Thm_GroundTheory_LocalField_Padic_maximalUnramifiedExtension_eq_adjoin_rootsOfUnity
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_25.hex_45.Thm_GroundTheory_LocalField_abelianRestrict_mk
import Theorems.hex_b2.hex_95.Thm_GroundTheory_LocalField_coe_conjUnits
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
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
import Theorems.hex_30.hex_e9.Thm_GroundTheory_LocalField_unramifiedDegree_maximalUnramifiedExtensionFrobenius
import Theorems.hex_b7.hex_55.Thm_GroundTheory_LocalField_unramifiedDegree_of_mk_eq_localReciprocityLimit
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
open IntermediateField ValuativeRel
open GroundTheory GroundTheory.LocalField
open Abstract GroundTheory.LocalField.FormalGroup
open GroundTheory.LocalField.Padic
variable (p : ℕ) [hp : Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra ℚ_[p] Ω] [IsSepClosure ℚ_[p] Ω]
namespace GroundTheory.LocalField.Padic
theorem _root_.solution (x : ℚ_[p]ˣ) (u : ℤ_[p]ˣ) (r : ℤ)
    (hx : (x : ℚ_[p]) = ((u : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ r) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : (σ : TopologicalAbelianization (Ω ≃ₐ[ℚ_[p]] Ω)) = localReciprocityLimit ℚ_[p] Ω x)
    {m : ℕ} (hm : m.Coprime p) {ζ : Ω} (hζ : ζ ^ m = 1) :
    σ ζ = ζ ^ (((ZMod.unitOfCoprime p hm.symm ^ r : (ZMod m)ˣ) : ZMod m)).val := by
  have : IsSepClosed Ω := IsSepClosure.sep_closed ℚ_[p]
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by
    subst h
    exact hp.out.one_lt.ne' ((Nat.coprime_zero_left p).1 hm)
  have hζur : ζ ∈ maximalUnramifiedExtension ℚ_[p] Ω := by
    rw [maximalUnramifiedExtension_eq_adjoin_rootsOfUnity]
    exact subset_adjoin _ _ ⟨m, hm0, hm, hζ⟩
  have hdeg := unramifiedDegree_of_mk_eq_localReciprocityLimit hσ
  rw [ord_eq_of_eq_mul_zpow p x u r hx] at hdeg
  have hres : σ.restrictNormal (maximalUnramifiedExtension ℚ_[p] Ω) =
      maximalUnramifiedExtensionFrobenius ℚ_[p] Ω ^ r := by
    apply unramifiedDegree_maximalUnramifiedExtension_injective
    rw [unramifiedDegree_restrictNormal, hdeg, map_zpow,
      unramifiedDegree_maximalUnramifiedExtensionFrobenius, ← ofAdd_zsmul, zsmul_one]
  have hξ : (⟨ζ, hζur⟩ : maximalUnramifiedExtension ℚ_[p] Ω) ^ m = 1 :=
    Subtype.ext (by simpa using hζ)
  have c := AlgEquiv.restrictNormal_commutes σ (maximalUnramifiedExtension ℚ_[p] Ω) ⟨ζ, hζur⟩
  rw [hres] at c
  rw [frobenius_zpow_apply_of_pow_eq_one p hm r hξ] at c
  change ((⟨ζ, hζur⟩ ^ _ : maximalUnramifiedExtension ℚ_[p] Ω) : Ω) = σ ζ at c
  rw [← c, SubmonoidClass.coe_pow]
end GroundTheory.LocalField.Padic
