-- Prove2me | solution 1 for GlobalTheory.JR.WeilQuad.NonNorm.level1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:43:14.151584+00:00
-- url     : https://prove2.me/submissions/202f603f-1332-4654-891a-13fae43fec71

import Mathlib
import Definitions.hex_6c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsStableGauss
import Definitions.hex_c1.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableQuadraticGaussIntegralMulNormStatement
import Definitions.hex_e8.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuadraticStarStructure
import Definitions.hex_5c.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyMeasAndReps
import Definitions.hex_37.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedQuadraticExistsIntegersUniformiserStatement
import Definitions.hex_fc.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HermitianTraceDualIntegersEqUniformizerPowStatement
import Definitions.hex_2e.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HaarMeasureLUnitSmulAbsKSqStatement
import Definitions.hex_60.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuadraticGaussIntegralStableOfDualLatticeStatement
import Definitions.hex_c6.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidueGaussIntegralNormFormStatement
import Definitions.hex_7a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussAtUniformiser
import Theorems.hex_a0.hex_a7.Thm_GlobalTheory_JR_WeilQuad_NonNorm_NL_algebraMap
import Theorems.hex_35.hex_bd.Thm_GlobalTheory_JR_WeilQuad_NonNorm_kerL_mul_left
import Theorems.hex_df.hex_6c.Thm_GlobalTheory_JR_WeilQuad_NonNorm_kerL_one
import Theorems.hex_b5.hex_b7.Thm_GlobalTheory_JR_WeilQuad_NonNorm_trace_algebraMap_mul
import Theorems.hex_ab.hex_c9.Thm_GlobalTheory_JR_WeilQuad_NonNorm_scaledSub_eq_image
import Theorems.hex_50.hex_4f.Thm_GlobalTheory_JR_Et_quadratic_structure
import Theorems.hex_87.hex_75.Thm_GlobalTheory_T_quadraticGaussIntegral_stable_of_dual_lattice
import Theorems.hex_f1.hex_ab.Thm_GlobalTheory_T_residue_gauss_integral_norm_form
import Theorems.hex_3a.hex_d8.Thm_GroundTheory_Automorphic_HermitianForm_equivOfIsometry_apply
import Theorems.hex_52.hex_ac.Thm_GroundTheory_Automorphic_HermitianForm_restrict_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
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
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.HermitianForm.equivOfIsometry_apply
attribute [local simp] GroundTheory.Automorphic.HermitianForm.restrict_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
open GlobalTheory.JR GlobalTheory.JR.WeilQuad Matrix MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.WeilQuad GlobalTheory.JR.WeilQuad.NonNorm
variable {F E : Type} [NontriviallyNormedField F] [NontriviallyNormedField E] [NormedAlgebra F E] [StarRing E]
namespace GlobalTheory.JR.WeilQuad.NonNorm
theorem _root_.solution : ∀ (F E : Type) [NontriviallyNormedField F] [NontriviallyNormedField E] [NormedAlgebra F E] [StarRing E] [Unram F E] (A : Et F E) (ψ : AddChar F ℂ) (x : A.K) (μ : Measure A.L), IsStdChar ψ → μ.IsAddHaarMeasure → IsField A.K → IsField A.L → ∀ (O : Subring A.L) (ϖ : A.Kˣ), IsOpen (O : Set A.L) → IsCompact (O : Set A.L) → (∀ y ∈ O, star y ∈ O) → algebraMap A.K A.L (ϖ : A.K) ∈ O → (¬ ∃ z ∈ O, algebraMap A.K A.L (ϖ : A.K) * z = 1) → (∀ y ∈ O, (∃ z ∈ O, y = algebraMap A.K A.L (ϖ : A.K) * z) ∨ ∃ z ∈ O, y * z = 1) → (∀ s : A.K, algebraMap A.K A.L s ∈ O → ∃ z ∈ O, Algebra.trace A.K A.L z = s) → (∀ s : A.K, algebraMap A.K A.L s ∈ O → (∃ r ∈ O, algebraMap A.K A.L s * r = 1) → ∃ w ∈ O, A.NL w = s) → μ {y : A.L | ∃ z ∈ O, y = algebraMap A.K A.L (ϖ : A.K) * z} = ENNReal.ofReal (A.absK (ϖ : A.K) ^ 2) * μ (O : Set A.L) → ∀ t : A.K, {y : A.L | ∀ m ∈ O, A.kerL ψ (t * x) y m = 1} = {y : A.L | ∃ z ∈ O, y = algebraMap A.K A.L (ϖ : A.K) * z} → IsStableGauss A ψ x μ t (-((A.absK (ϖ : A.K) : ℝ) : ℂ) * (((μ (O : Set A.L)).toReal : ℝ) : ℂ)) := by
  intro F E _ _ _ _ _ A ψ x μ hψ hμ hK hL O ϖ hOo hOc hOs hϖO hϖu hdich htr hnorm hsc t hD
  obtain ⟨-, hinj, hN, htrL, -⟩ := GlobalTheory.JR.Et.quadratic_structure F E A
  have hmemD : ∀ y : A.L, (∀ m ∈ O, A.kerL ψ (t * x) y m = 1) ↔ ∃ z ∈ O, y = algebraMap A.K A.L ϖ * z := fun y => by
    have := congrArg (y ∈ ·) hD
    simpa using this

  have hϖD : ∀ m ∈ O, A.kerL ψ (t * x) (algebraMap A.K A.L ϖ) m = 1 := (hmemD _).2 ⟨1, O.one_mem, by simp⟩
  have hψϖ : ∀ s : A.K, algebraMap A.K A.L s ∈ O → A.psiK ψ (t * x * ϖ * s) = 1 := fun s hs => by
    obtain ⟨w, hw, hws⟩ := htr s hs
    have := hϖD w hw
    simp only [Et.kerL, A.star_K, trace_algebraMap_mul, hws] at this
    rwa [← mul_assoc] at this

  have hnt : ∃ s : A.K, algebraMap A.K A.L s ∈ O ∧ A.psiK ψ (t * x * s) ≠ 1 := by
    by_contra hcon
    push_neg at hcon
    have h1 : ∀ m ∈ O, A.kerL ψ (t * x) 1 m = 1 := fun m hm => by
      rw [kerL_one]
      exact hcon _ (by rw [htrL]; exact O.add_mem hm (hOs m hm))
    obtain ⟨z, hz, hz1⟩ := (hmemD 1).1 h1
    exact hϖu ⟨z, hz, hz1.symm⟩

  let M := scaledSub A O ϖ
  have hMo : IsOpen (M : Set A.L) := by
    rw [scaledSub_eq_image]; exact (mulHomeo A ϖ).isOpenMap _ hOo
  have hMc : IsCompact (M : Set A.L) := by
    rw [scaledSub_eq_image]; exact hOc.image (mulHomeo A ϖ).continuous
  have hM : ∀ m ∈ M, A.psiK ψ (t * x * A.NL m) = 1 := by
    rintro _ ⟨z, hz, rfl⟩
    have hs : algebraMap A.K A.L ((ϖ : A.K) * A.NL z) ∈ O := by
      rw [map_mul, hN]; exact O.mul_mem hϖO (O.mul_mem hz (hOs z hz))
    have := hψϖ _ hs
    have hmul : A.NL (algebraMap A.K A.L ϖ * z) = A.NL (algebraMap A.K A.L ϖ) * A.NL z :=
      map_mul (Algebra.norm A.K) _ _
    rw [hmul, NL_algebraMap, show (ϖ : A.K) ^ 2 * A.NL z = (ϖ : A.K) * ((ϖ : A.K) * A.NL z) by ring]
    rwa [← mul_assoc]
  have hDeq : ((O.toAddSubgroup : AddSubgroup A.L) : Set A.L) =
      {y : A.L | ∀ m ∈ M, A.kerL ψ (t * x) y m = 1} := by
    ext y
    simp only [Subring.coe_toAddSubgroup, SetLike.mem_coe, Set.mem_setOf_eq]
    have e1 : (∀ m ∈ M, A.kerL ψ (t * x) y m = 1) ↔ ∀ m ∈ O, A.kerL ψ (t * x) (algebraMap A.K A.L ϖ * y) m = 1 := by
      constructor
      · intro h m hm; rw [kerL_mul_left]; exact h _ ⟨m, hm, rfl⟩
      · rintro h _ ⟨m, hm, rfl⟩; rw [← kerL_mul_left]; exact h m hm
    rw [e1, hmemD]
    constructor
    · intro hy; exact ⟨y, hy, rfl⟩
    · rintro ⟨z, hz, hzy⟩
      have hc : y = z := by
        have := congrArg (fun w => algebraMap A.K A.L ((ϖ⁻¹ : A.Kˣ) : A.K) * w) hzy
        simpa only [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] using this
      rw [hc]; exact hz
  have hG := GlobalTheory.T.quadraticGaussIntegral_stable_of_dual_lattice F E A ψ x μ hψ hμ t M O.toAddSubgroup hMo hMc hOo hOc hM hDeq
  convert hG using 1
  simp only [gaussInt, Subring.coe_toAddSubgroup]
  rw [GlobalTheory.T.residue_gauss_integral_norm_form F E A ψ μ hψ hμ hK hL O ϖ hOo hOc hOs hϖO hϖu hdich hnorm hsc (t * x) hψϖ hnt]
end GlobalTheory.JR.WeilQuad.NonNorm
