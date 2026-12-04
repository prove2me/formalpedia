-- Prove2me | Definitions.hex_52.hex_92.Def_GroundTheory_PAdicHodge_FieldOfNorms
-- name    : GroundTheory_PAdicHodge_FieldOfNorms
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T13:43:33.236392+00:00
-- url     : https://prove2.me/theorems/5292b29f-bb53-5c2e-8561-71bc7aa48707
-- title:
--   Field Of Norms
-- statement:
--   Definitions and structural lemmas for Field Of Norms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNorms.lean

import Mathlib
import Definitions.hex_1e.hex_27.Def_GroundTheory_PAdicHodge_FieldOfNormsDef
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_54.hex_36.Thm_GroundTheory_LocalField_coe_integerAlgEquivOfAlgEquiv_apply
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_6e.hex_c4.Thm_GroundTheory_LocalField_herbrandPhiOrderIso_apply
import Theorems.hex_d7.hex_10.Thm_GroundTheory_LocalField_herbrandPhi_herbrandPsi
import Theorems.hex_a8.hex_04.Thm_GroundTheory_LocalField_herbrandPsi_herbrandPhi
import Theorems.hex_9c.hex_68.Thm_GroundTheory_LocalField_herbrandPsi_zero
import Theorems.hex_41.hex_1c.Thm_GroundTheory_LocalField_lowerIndex_inv
import Theorems.hex_fe.hex_dd.Thm_GroundTheory_LocalField_lowerIndex_one
import Theorems.hex_cf.hex_63.Thm_GroundTheory_LocalField_lowerIndex_restrictScalars
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_40.hex_4f.Thm_GroundTheory_LocalField_ramificationQuotientToUnits_mk
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_54.hex_03.Thm_GroundTheory_LocalField_upperRamificationGroup_herbrandPhi
import Theorems.hex_d8.hex_72.Thm_GroundTheory_LocalField_upperRamificationGroup_zero
import Theorems.hex_cb.hex_b4.Thm_GroundTheory_PAdicHodge_APFData_isTowerFor
import Theorems.hex_f4.hex_ab.Thm_GroundTheory_PAdicHodge_IsStrictlyAPF_nonempty_apfData
import Theorems.hex_8f.hex_b8.Thm_GroundTheory_PAdicHodge_NormTower_Fam_one_val
import Theorems.hex_93.hex_69.Thm_GroundTheory_PAdicHodge_NormTower_Fam_zero_val
import Theorems.hex_7e.hex_26.Thm_GroundTheory_PAdicHodge_NormTower_N_one
import Theorems.hex_4e.hex_a8.Thm_GroundTheory_PAdicHodge_NormTower_N_zero
import Theorems.hex_26.hex_65.Thm_GroundTheory_PAdicHodge_NormTower_Plus_charP
import Theorems.hex_93.hex_47.Thm_GroundTheory_PAdicHodge_NormTower_Plus_natCast_p
import Theorems.hex_8c.hex_ba.Thm_GroundTheory_PAdicHodge_nrm_eq_zero
import Theorems.hex_3e.hex_d6.Thm_GroundTheory_PAdicHodge_nrm_neg
import Theorems.hex_37.hex_38.Thm_GroundTheory_PAdicHodge_nrm_one
import Theorems.hex_7c.hex_36.Thm_GroundTheory_PAdicHodge_nrm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_integerAlgEquivOfAlgEquiv_apply
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.herbrandPhiOrderIso_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhi_herbrandPsi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_herbrandPhi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_zero
attribute [local simp] GroundTheory.LocalField.lowerIndex_inv
attribute [local simp] GroundTheory.LocalField.lowerIndex_one
attribute [local simp] GroundTheory.LocalField.lowerIndex_restrictScalars
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.ramificationQuotientToUnits_mk
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_herbrandPhi
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_zero
attribute [local simp] GroundTheory.PAdicHodge.NormTower.Fam.one_val
attribute [local simp] GroundTheory.PAdicHodge.NormTower.Fam.zero_val
attribute [local simp] GroundTheory.PAdicHodge.NormTower.N_one
attribute [local simp] GroundTheory.PAdicHodge.NormTower.N_zero
attribute [local simp] GroundTheory.PAdicHodge.nrm_eq_zero
attribute [local simp] GroundTheory.PAdicHodge.nrm_neg
attribute [local simp] GroundTheory.PAdicHodge.nrm_one
attribute [local simp] GroundTheory.PAdicHodge.nrm_zero


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel Filter Topology IntermediateField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [IsGalois K Ω]
  {L : IntermediateField K Ω} [IsGalois K L]
  [hsapf : Fact (IsStrictlyAPF K Ω L)] [hinf : Fact (¬ FiniteDimensional K L)]
namespace FieldOfNorms
variable (K Ω L) in

def apfData : APFData L := Classical.choice (IsStrictlyAPF.nonempty_apfData hsapf.out)
variable (K Ω L) in

def tower : NormTower K Ω (ringChar 𝓀[K]) := (apfData K Ω L).tower hinf.out
theorem isTowerFor : (tower K Ω L).IsTowerFor L := (apfData K Ω L).isTowerFor hinf.out
variable (K Ω L) in

def equivFam : FieldOfNorms K Ω L ≃ (tower K Ω L).Fam := isTowerFor.equiv _ _
instance instField : Field (FieldOfNorms K Ω L) := (equivFam K Ω L).field
theorem equivFam_mul (x y : FieldOfNorms K Ω L) :
    equivFam K Ω L (x * y) = equivFam K Ω L x * equivFam K Ω L y :=
  (equivFam K Ω L).apply_symm_apply _
theorem equivFam_add (x y : FieldOfNorms K Ω L) :
    equivFam K Ω L (x + y) = equivFam K Ω L x + equivFam K Ω L y :=
  (equivFam K Ω L).apply_symm_apply _
theorem equivFam_sub (x y : FieldOfNorms K Ω L) :
    equivFam K Ω L (x - y) = equivFam K Ω L x - equivFam K Ω L y :=
  (equivFam K Ω L).apply_symm_apply _
theorem equivFam_zero : equivFam K Ω L (0 : FieldOfNorms K Ω L) = 0 :=
  (equivFam K Ω L).apply_symm_apply _
theorem equivFam_natCast (n : ℕ) : equivFam K Ω L (n : FieldOfNorms K Ω L) = n :=
  (equivFam K Ω L).apply_symm_apply _
variable (K Ω L) in

def ringEquivFam : FieldOfNorms K Ω L ≃+* (tower K Ω L).Fam where
  __ := equivFam K Ω L
  map_mul' := equivFam_mul
  map_add' := equivFam_add
instance charP : CharP (FieldOfNorms K Ω L) (ringChar 𝓀[K]) :=
  (CharP.charP_iff_prime_eq_zero (APFData.fact_prime (K := K)).out).mpr (by
    apply (equivFam K Ω L).injective
    rw [equivFam_natCast, equivFam_zero]
    exact NormTower.Fam.natCast_p)
def abv : AbsoluteValue (FieldOfNorms K Ω L) ℝ where
  toFun x := ‖equivFam K Ω L x‖
  map_mul' x y := by simp only [equivFam_mul, norm_mul]
  nonneg' x := norm_nonneg _
  eq_zero' x := by
    rw [norm_eq_zero, ← equivFam_zero, (equivFam K Ω L).injective.eq_iff]
  add_le' x y := by simp only [equivFam_add]; exact norm_add_le _ _
instance instNormedField : NormedField (FieldOfNorms K Ω L) := (abv (K := K) (Ω := Ω) (L := L)).toNormedField
theorem norm_def (x : FieldOfNorms K Ω L) : ‖x‖ = ‖equivFam K Ω L x‖ := rfl
variable (K Ω L) in

def isometryEquivFam : FieldOfNorms K Ω L ≃ᵢ (tower K Ω L).Fam where
  __ := equivFam K Ω L
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, norm_def, equivFam_sub]
    rfl
instance instIsUltrametricDist : IsUltrametricDist (FieldOfNorms K Ω L) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y ↦ by
    simp only [norm_def, equivFam_add]
    exact IsUltrametricDist.norm_add_le_max _ _
instance instNontriviallyNormedField : NontriviallyNormedField (FieldOfNorms K Ω L) where
  non_trivial := by
    obtain ⟨z, hz⟩ := NontriviallyNormedField.non_trivial (α := (tower K Ω L).Fam)
    exact ⟨(equivFam K Ω L).symm z, by rw [norm_def, Equiv.apply_symm_apply]; exact hz⟩
instance instLocallyCompactSpace : LocallyCompactSpace (FieldOfNorms K Ω L) :=
  ((isometryEquivFam K Ω L).toHomeomorph.locallyCompactSpace_iff).mpr inferInstance
instance instValuativeRel : ValuativeRel (FieldOfNorms K Ω L) :=
  ValuativeRel.ofValuation (NormedField.valuation (K := FieldOfNorms K Ω L))
theorem vle_iff_norm_le (x y : FieldOfNorms K Ω L) : x ≤ᵥ y ↔ ‖x‖ ≤ ‖y‖ := by
  change NormedField.valuation x ≤ NormedField.valuation y ↔ _
  exact NNReal.coe_le_coe
instance instCompatible : (NormedField.valuation (K := FieldOfNorms K Ω L)).Compatible :=
  Valuation.Compatible.ofValuation _
instance instIsValuativeTopology : IsValuativeTopology (FieldOfNorms K Ω L) := by
  let : Valued (FieldOfNorms K Ω L) NNReal := NormedField.toValued
  have : (Valued.v : Valuation (FieldOfNorms K Ω L) NNReal).Compatible := instCompatible
  exact GroundTheory.LocalField.isValuativeTopology_of_valued
instance instIsNontrivial : IsNontrivial (FieldOfNorms K Ω L) := by
  obtain ⟨z, hz⟩ := NontriviallyNormedField.non_trivial (α := FieldOfNorms K Ω L)
  refine ⟨⟨valuation _ z, ?_, ?_⟩⟩
  · rw [ne_eq, Valuation.zero_iff, ← norm_eq_zero]
    linarith
  · intro h
    have h2 : z ≤ᵥ (1 : FieldOfNorms K Ω L) := by
      rw [Valuation.vle_iff_le (valuation _), h, map_one]
    rw [vle_iff_norm_le, norm_one] at h2
    linarith
instance instIsNonarchimedeanLocalField : IsNonarchimedeanLocalField (FieldOfNorms K Ω L) where
  toIsValuativeTopology := inferInstance
  toLocallyCompactSpace := inferInstance
  toIsNontrivial := inferInstance
end FieldOfNorms
section Limit
variable {K' : Type*} [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
  {Ω' : Type*} [Field Ω'] [ValuativeRel Ω'] [TopologicalSpace Ω'] [IsValuativeTopology Ω']
  [Algebra K' Ω'] [ValuativeExtension K' Ω'] [Algebra.IsAlgebraic K' Ω']
variable {p : ℕ} {t : NormTower K' Ω' p}
end Limit
namespace FieldOfNorms
end FieldOfNorms
end GroundTheory.PAdicHodge


