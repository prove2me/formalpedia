-- Prove2me | Definitions.hex_bc.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_LocallyCompactAEf
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_LocallyCompactAEf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T13:02:59.334951+00:00
-- url     : https://prove2.me/theorems/bc26cb22-b4ab-5427-a3f6-293642df3162
-- title:
--   Locally Compact AEf
-- statement:
--   Definitions and structural lemmas for Locally Compact AEf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/LocallyCompactAEf.lean

import Definitions.hex_12.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_MeasureEqRelIndexMul
import Definitions.hex_60.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_RelIndexUH
import Definitions.hex_8e.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_LeviSizesMeasurable
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_55.hex_44.Thm_PI_IwaMeasEx_MF_haar_map_eq_relIndex
import Theorems.hex_b7.hex_53.Thm_PI_IwaMeasEx_MF_measure_eq_relIndex_mul
import Theorems.hex_34.hex_4c.Thm_PI_IwaMeasEx_Nrm_isCompact_IntAf
import Theorems.hex_4b.hex_fb.Thm_PI_IwaMeasEx_Nrm_isOpen_IntAf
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
noncomputable section
namespace P2MCheckedHaarMeasure
open MeasureTheory Measure Set
open scoped ENNReal NNReal

section Idx

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]

@[to_additive measure_eq_addRelIndex_mul]
private theorem measure_eq_relIndex_mul (μ : Measure G) [IsMulLeftInvariant μ] {U W : Subgroup G} (hWU : W ≤ U)
    (hU : MeasurableSet (U : Set G)) (hW : MeasurableSet (W : Set G)) (hfin : W.relIndex U ≠ 0) :
    μ U = W.relIndex U * μ W := by
  classical
  have hcard : Nat.card (U ⧸ W.subgroupOf U) = W.relIndex U := rfl
  haveI : Finite (U ⧸ W.subgroupOf U) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hfin)
  letI : Fintype (U ⧸ W.subgroupOf U) := Fintype.ofFinite _
  choose r hr using fun q : U ⧸ W.subgroupOf U => QuotientGroup.mk_surjective q
  have hC : (U : Set G) = ⋃ q, (fun x => ((r q : U) : G)⁻¹ * x) ⁻¹' (W : Set G) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, SetLike.mem_coe]
    constructor
    · intro hx
      refine ⟨(QuotientGroup.mk (⟨x, hx⟩ : U) : U ⧸ W.subgroupOf U), ?_⟩
      have h := QuotientGroup.eq.mp (hr (QuotientGroup.mk (⟨x, hx⟩ : U)))
      rw [Subgroup.mem_subgroupOf] at h
      simpa using h
    · rintro ⟨q, hq⟩
      have e : x = ((r q : U) : G) * (((r q : U) : G)⁻¹ * x) := by group
      rw [e]
      exact U.mul_mem (r q).2 (hWU hq)
  have hdisj : Pairwise (Function.onFun Disjoint fun q => (fun x => ((r q : U) : G)⁻¹ * x) ⁻¹' (W : Set G)) := by
    intro q q' hne
    change Disjoint ((fun x => ((r q : U) : G)⁻¹ * x) ⁻¹' (W : Set G))
      ((fun x => ((r q' : U) : G)⁻¹ * x) ⁻¹' (W : Set G))
    refine Set.disjoint_left.mpr ?_
    intro x hx hx'
    apply hne
    simp only [Set.mem_preimage, SetLike.mem_coe] at hx hx'
    rw [← hr q, ← hr q']
    refine QuotientGroup.eq.mpr ?_
    rw [Subgroup.mem_subgroupOf]
    have key : ((r q : U) : G)⁻¹ * ((r q' : U) : G) ∈ W := by
      have e : ((r q : U) : G)⁻¹ * ((r q' : U) : G) =
          (((r q : U) : G)⁻¹ * x) * (((r q' : U) : G)⁻¹ * x)⁻¹ := by group
      rw [e]
      exact W.mul_mem hx (W.inv_mem hx')
    simpa using key
  have hmeas : ∀ q, MeasurableSet ((fun x => ((r q : U) : G)⁻¹ * x) ⁻¹' (W : Set G)) :=
    fun q => hW.preimage (measurable_const_mul _)
  have hval : ∀ q, μ ((fun x => ((r q : U) : G)⁻¹ * x) ⁻¹' (W : Set G)) = μ W :=
    fun q => measure_preimage_mul μ _ _
  have hfc : (Fintype.card (U ⧸ W.subgroupOf U) : ℝ≥0∞) = (W.relIndex U : ℝ≥0∞) := by
    rw [← Nat.card_eq_fintype_card, hcard]
  rw [hC, measure_iUnion hdisj hmeas, tsum_fintype]
  simp only [hval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hfc]

end Idx
section Scale

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

@[to_additive addHaar_map_eq_addRelIndex]
private theorem haar_map_eq_relIndex (φ : G ≃ₜ* G) (U : Subgroup G) (hUo : IsOpen (U : Set G))
    (hUc : IsCompact (U : Set G))
    (h1 : (U ⊓ U.comap φ.toMulEquiv.toMonoidHom).relIndex U ≠ 0)
    (h2 : (U ⊓ U.comap φ.toMulEquiv.toMonoidHom).relIndex (U.comap φ.toMulEquiv.toMonoidHom) ≠ 0) :
    (haar : Measure G).map φ = ENNReal.ofReal
      (((U ⊓ U.comap φ.toMulEquiv.toMonoidHom).relIndex (U.comap φ.toMulEquiv.toMonoidHom) : ℝ) /
        ((U ⊓ U.comap φ.toMulEquiv.toMonoidHom).relIndex U : ℝ)) • (haar : Measure G) := by
  classical
  have hφm : Measurable φ := φ.continuous.measurable
  have hW'set : ((U.comap φ.toMulEquiv.toMonoidHom : Subgroup G) : Set G) = φ ⁻¹' (U : Set G) := by
    first
      | rfl
      | (ext x; rfl)
      | (ext x; simp)
  have hUm : MeasurableSet (U : Set G) := hUo.measurableSet
  have hW'o : IsOpen ((U.comap φ.toMulEquiv.toMonoidHom : Subgroup G) : Set G) := by
    rw [hW'set]; exact hUo.preimage φ.continuous
  have hVo : IsOpen ((U ⊓ U.comap φ.toMulEquiv.toMonoidHom : Subgroup G) : Set G) := by
    rw [Subgroup.coe_inf]; exact hUo.inter hW'o
  have eU := measure_eq_relIndex_mul (haar : Measure G) (U := U)
    (W := U ⊓ U.comap φ.toMulEquiv.toMonoidHom) inf_le_left hUm hVo.measurableSet h1
  have eW := measure_eq_relIndex_mul (haar : Measure G)
    (U := U.comap φ.toMulEquiv.toMonoidHom) (W := U ⊓ U.comap φ.toMulEquiv.toMonoidHom)
    inf_le_right hW'o.measurableSet hVo.measurableSet h2
  have hV0 : (haar : Measure G) ((U ⊓ U.comap φ.toMulEquiv.toMonoidHom : Subgroup G) : Set G) ≠ 0 :=
    hVo.measure_ne_zero _ ⟨1, Subgroup.one_mem _⟩
  have hVtop : (haar : Measure G) ((U ⊓ U.comap φ.toMulEquiv.toMonoidHom : Subgroup G) : Set G) ≠ ∞ :=
    ((measure_mono (SetLike.coe_subset_coe.mpr
      (inf_le_left : U ⊓ U.comap φ.toMulEquiv.toMonoidHom ≤ U))).trans_lt hUc.measure_lt_top).ne
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0∞, (haar : Measure G).map φ = c • (haar : Measure G) := by
    haveI hreg : Regular (haar : Measure G) := by
      first
        | infer_instance
        | exact regular_haarMeasure
    haveI : IsHaarMeasure ((haar : Measure G).map φ) := by
      first
        | infer_instance
        | exact ContinuousMulEquiv.isHaarMeasure_map (haar : Measure G) φ
        | exact φ.isHaarMeasure_map (haar : Measure G)
        | exact isHaarMeasure_map (haar : Measure G) φ.toMulEquiv.toMonoidHom φ.continuous
            φ.surjective φ.toHomeomorph.isClosedEmbedding.tendsto_cocompact
    haveI : Regular ((haar : Measure G).map φ) := by
      first
        | infer_instance
        | exact Regular.map (μ := (haar : Measure G)) φ.toHomeomorph
        | exact hreg.map φ.toHomeomorph
    first
      | exact ⟨_, (isMulLeftInvariant_eq_smul_of_regular ((haar : Measure G).map φ)
          (haar : Measure G)).trans (ENNReal.smul_def _ _)⟩
      | exact ⟨_, (isMulLeftInvariant_eq_smul_of_regular ((haar : Measure G).map φ)
          (haar : Measure G)).trans rfl⟩
      | exact ⟨_, haarMeasure_unique ((haar : Measure G).map φ) _⟩
      | exact ⟨_, (isMulLeftInvariant_eq_smul_of_regular ((haar : Measure G).map φ)
          (haar : Measure G)).trans (by ext s _; simp)⟩
  have hνU : (haar : Measure G).map φ (U : Set G) = (c • (haar : Measure G)) (U : Set G) := by
    rw [hc]
  rw [Measure.map_apply hφm hUm, ← hW'set, Measure.smul_apply, smul_eq_mul, eU, eW,
    ← mul_assoc] at hνU
  have hca : c * ((U ⊓ U.comap φ.toMulEquiv.toMonoidHom).relIndex U : ℝ≥0∞) =
      ((U ⊓ U.comap φ.toMulEquiv.toMonoidHom).relIndex (U.comap φ.toMulEquiv.toMonoidHom) : ℝ≥0∞) := by
    first
      | exact ((ENNReal.mul_eq_mul_right hV0 hVtop).mp hνU).symm
      | exact ((ENNReal.mul_left_inj hV0 hVtop).mp hνU).symm
      | (have h' := congrArg (· / (haar : Measure G)
            ((U ⊓ U.comap φ.toMulEquiv.toMonoidHom : Subgroup G) : Set G)) hνU
         simp only [ENNReal.mul_div_cancel_right hV0 hVtop] at h'
         exact h'.symm)
  rw [hc]
  congr 1
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h1)), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast, ENNReal.eq_div_iff (by exact_mod_cast h1) (by simp), mul_comm]
  exact hca

end Scale

end P2MCheckedHaarMeasure
alias PI.IwaMeasEx.MF.measure_eq_addRelIndex_mul := P2MCheckedHaarMeasure.measure_eq_addRelIndex_mul
#print axioms PI.IwaMeasEx.MF.measure_eq_addRelIndex_mul
#print axioms P2MCheckedHaarMeasure.measure_eq_relIndex_mul
alias PI.IwaMeasEx.MF.addHaar_map_eq_addRelIndex := P2MCheckedHaarMeasure.addHaar_map_eq_addRelIndex
#print axioms PI.IwaMeasEx.MF.addHaar_map_eq_addRelIndex
#print axioms P2MCheckedHaarMeasure.haar_map_eq_relIndex
end
namespace PI.IwaMeasEx.MFI
open MeasureTheory Measure NumberField
open scoped ENNReal NNReal TensorProduct
open Formalism.MainNotions.S Formalism.L2.S.S7.GLOne PI.IwaMeasEx.Nrm
section
variable (I : AutInst)
attribute [local instance] AfT.tAf Nrm.topRing Nrm.t2 Nrm.mAf Nrm.borel_mAf
theorem locallyCompact_AEf : LocallyCompactSpace (AEf I) :=
  IsCompact.locallyCompactSpace_of_mem_nhds_of_addGroup (isCompact_IntAf I)
    ((isOpen_IntAf I).mem_nhds (zero_mem _))
attribute [local instance] locallyCompact_AEf
def mulU (u : (AEf I)ˣ) : AEf I ≃ₜ+ AEf I where
  toFun x := (u : AEf I) * x
  invFun x := ((u⁻¹ : (AEf I)ˣ) : AEf I) * x
  left_inv x := by simp only [← mul_assoc, Units.inv_mul, one_mul]
  right_inv x := by simp only [← mul_assoc, Units.mul_inv, one_mul]
  map_add' x y := mul_add _ _ _
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id
end
end PI.IwaMeasEx.MFI
end


