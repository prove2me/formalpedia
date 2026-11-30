-- Prove2me | solution 1 for GlobalTheory.TameLabels.wild_of_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:24:12.729914+00:00
-- url     : https://prove2.me/submissions/a748b05b-f7c3-4015-bb8d-e9c7ee8bf04f

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Definitions.hex_9a.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TameGeneratorProjectors
import Definitions.hex_64.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ListFormLabels
import Definitions.hex_c7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPowApplyDivSubOneLt
import Definitions.hex_12.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfNotIsConjPl
import Definitions.hex_f0.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SubMemMaximalIdealIff
import Definitions.hex_58.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepthZeroLabelsOfLabelLaws
import Theorems.hex_b8.hex_3c.Thm_GlobalTheory_TameLabels_valuation_apply_of_mem_Dec
import Theorems.hex_5c.hex_48.Thm_GlobalTheory_TameLabels_cong_mul
import Theorems.hex_f4.hex_58.Thm_GlobalTheory_TameLabels_cong_of_valuation_eq
import Theorems.hex_bb.hex_f7.Thm_GlobalTheory_TameLabels_cong_pow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TameLabels
open NumberField IsDedekindDomain Polynomial Formalism.BasicNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] {A : ValuationSubring Ω}
namespace GlobalTheory.TameLabels
theorem _root_.solution [IsAlgClosure E Ω] {t φ : G E Ω} {q : ℕ} (ht : t ∈ Ine (F := E) A) (hφ : IsFrob A q φ)
    (y : Ω) (hy : y ≠ 0) : A.valuation (((t ^ q)⁻¹ * (φ * t * φ⁻¹)) y / y - 1) < 1 := by
  have hy0 : A.valuation y ≠ 0 := by simpa using hy
  have hφD : φ ∈ Dec (F := E) A := hφ.1
  have htq : t ^ q ∈ Dec (F := E) A := (Dec (F := E) A).pow_mem ht.1 q
  set z := (φ⁻¹ : G E Ω) y with hz
  have hzv : A.valuation z = A.valuation y := valuation_apply_of_mem_Dec ((Dec (F := E) A).inv_mem hφD) y
  have hφz : φ z = y := mul_inv_apply y
  have hu : A.valuation (t z / z) = 1 := by
    rw [map_div₀, valuation_apply_of_mem_Dec ht.1, hzv, div_self hy0]
  have hu' : A.valuation (t y / y) = 1 := by
    rw [map_div₀, valuation_apply_of_mem_Dec ht.1, div_self hy0]
  have h1 : A.valuation (φ (t z) / y - (t z / z) ^ q) < 1 := by
    have := hφ.2 _ hu.le
    rwa [map_div₀, hφz] at this
  have h2 : ∀ n : ℕ, A.valuation ((t z / z) ^ n - (t y / y) ^ n) < 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact cong_mul ih (cong_of_valuation_eq ht hy hzv) (by rw [map_pow, hu', one_pow]) hu.le
  have h3 : A.valuation (φ (t z) / y - (t ^ q) y / y) < 1 := by
    have e : φ (t z) / y - (t ^ q) y / y = (φ (t z) / y - (t z / z) ^ q) +
        (((t z / z) ^ q - (t y / y) ^ q) - ((t ^ q) y / y - (t y / y) ^ q)) := by ring
    rw [e]
    exact Valuation.map_add_lt _ h1 (Valuation.map_sub_lt _ (h2 q) (cong_pow ht hy q))
  rw [← valuation_apply_lt_one_iff htq]
  have hty : (t ^ q) y ≠ 0 := (_root_.map_ne_zero _).2 hy
  have e : (t ^ q) (((t ^ q)⁻¹ * (φ * t * φ⁻¹)) y / y - 1) =
      (φ (t z) / y - (t ^ q) y / y) * (y / (t ^ q) y) := by
    rw [map_sub, map_div₀, map_one, AlgEquiv.mul_apply, mul_inv_apply]
    show φ (t z) / _ - 1 = _
    field_simp
  rw [e, map_mul, map_div₀ A.valuation, valuation_apply_of_mem_Dec htq, div_self hy0, mul_one]
  exact h3
end GlobalTheory.TameLabels
