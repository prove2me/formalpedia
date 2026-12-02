-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreDimB_full_db31b2d52ef4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:07:22.015708+00:00
-- url     : https://prove2.me/submissions/fb0bdea6-b3d1-4f6e-b01e-5de921d2703e

import Mathlib
import Definitions.hex_3b.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_ContractMixedFieldStatement
import Definitions.hex_40.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PFibreMultiHomog
import Definitions.hex_25.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PEvalKerKrullDim
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_09.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ChangeOfModel
import Definitions.hex_ce.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FibreDimB
import Theorems.hex_8f.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreDimB_trdeg_eq_of_gen_73b4ff196423
import Theorems.hex_e7.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreDimB_trdeg_of_isArithVar_591484d6a292
import Theorems.hex_b2.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreDimB_aeval_mem_closure_f2d722505b4a
import Theorems.hex_dd.hex_36.Thm_P2M_GroundTheory_Heights__Heights_ConeTrdeg_proof_69ca55d428ae
import Theorems.hex_82.hex_08.Thm_P2M_GroundTheory_Heights__Heights_CoordConeArithVar_proof_c88814975c4f
import Theorems.hex_45.hex_14.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRational_proof_c27e72dcc134
import Theorems.hex_cf.hex_84.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRegular_proof_e9bfb864d7e9
import Theorems.hex_e9.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivCycleSupport_proof_d61a65c793bb
import Theorems.hex_23.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPrincipalDegree_proof_91cbdf9130a4
import Theorems.hex_84.hex_06.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyShift_proof_788f8a1a83b2
import Theorems.hex_b0.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyUnique_proof_e0340555c578
import Theorems.hex_2e.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ExistsForm_proof_d5dace6f400d
import Theorems.hex_25.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_GradedFinite_proof_4a0254b94345
import Theorems.hex_d5.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbAddBlock_proof_430964d65828
import Theorems.hex_fc.hex_48.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbDegreeBound_proof_bc085c65b8cd
import Theorems.hex_76.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_proof_2cb040962af2
import Theorems.hex_ce.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbIrrelevantZero_proof_ecf8ad090624
import Theorems.hex_38.hex_76.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumAdd_proof_059e7dc472f4
import Theorems.hex_92.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBaseChange_proof_a61ca187712b
import Theorems.hex_c5.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBase_proof_7031e1a11260
import Theorems.hex_f8.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumSymm_proof_70e6ef43d2f0
import Theorems.hex_b6.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumUnique_proof_a93d885aebf6
import Theorems.hex_a2.hex_00.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumZeroSlot_proof_c5f44b3a0cb0
import Theorems.hex_ec.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MixedDiffConst_proof_3f3db06eb8f6
import Theorems.hex_a8.hex_46.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MultEqualsCoeff_proof_7c9b0279ef2d
import Theorems.hex_70.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_proof_c7e248874611
import Theorems.hex_99.hex_19.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PolyOfDiffs_proof_8e68944cb141
import Theorems.hex_1e.hex_02.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PrimeFiltration_proof_ad209974f87b
import Theorems.hex_1d.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProductWithProjectiveSpace_proof_878b39cc99c3
import Theorems.hex_dc.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProjectionFormulaDegree_proof_0aacacc92e0d
import Theorems.hex_6f.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RelevantPrimeDimGe_proof_f3a1f51a2659
import Theorems.hex_0a.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameHilbFn_proof_75a7cbad319e
import Theorems.hex_2d.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameIntNum_proof_50f5ecdcc75d
import Theorems.hex_eb.hex_07.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiHomog_proof_0a47e7848016
import Theorems.hex_04.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiProjPrime_proof_175cae7f6f64
import Theorems.hex_a9.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SplitRelDeg_proof_9b289c5f4e63
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_73.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfModel_proof_a3d5592fe336
import Theorems.hex_04.hex_12.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IsomInvariance_proof_abfd41f7b4c0
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_61.hex_40.Thm_P2M_GroundTheory_Heights__Heights_IntDomainDim_proof_5fd7126bc8a9
import Theorems.hex_f1.hex_40.Thm_P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionCycle_proof_66fb8ab5357f
import Theorems.hex_9f.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionFibreMultiHomogeneous_proof_7a2ef7a4ee08
import Theorems.hex_1f.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionFifth_proof_593927831470
import Theorems.hex_fb.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionIntegral_proof_f9409fa74240
import Theorems.hex_1d.hex_af.Thm_P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionSecond_proof_8115ad68639e
import Theorems.hex_b0.hex_99.Thm_P2M_GroundTheory_Heights__Heights_Inter_Conservation_proof_64ddc3fb2a9b
import Theorems.hex_ae.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagR_proof_441a1a0d7a6f
import Theorems.hex_e7.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Inter_EvalKerKrullDim_proof_01f434838968
import Theorems.hex_e9.hex_87.Thm_P2M_GroundTheory_Heights__Heights_Inter_GenericPointExists_proof_ea6d93ea06df
import Theorems.hex_49.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_Inter_InductiveIntersectionFormula_proof_1eabbcf8aa5d
import Theorems.hex_9e.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_Inter_ProjectivePointVertical_proof_a79ac426f0e0
import Theorems.hex_92.hex_91.Thm_P2M_GroundTheory_Heights__Heights_Inter_PushforwardArithIntersection_proof_f5a8d74a2887
import Theorems.hex_f3.hex_96.Thm_P2M_GroundTheory_Heights__Heights_Inter_PushforwardProjectivePoint_proof_8635eeb8fcd1
import Theorems.hex_77.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_Inter_R1_proof_5e729333b915
import Theorems.hex_f8.hex_27.Thm_P2M_GroundTheory_Heights__Heights_Inter_RatR_proof_123a7cd2d031
import Theorems.hex_bc.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_Inter_RegularityAdditive_proof_017e746c1ac6
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_Heights__Heights_Inter_RegularityIndependence_proof_efef31d39b61
import Theorems.hex_e0.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Inter_SpecIntHeightFormula_proof_48f03df5f831
import Theorems.hex_4c.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumIsFieldIntersection_proof_69885316002f
import Theorems.hex_88.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumPoint_proof_19b16af12153
import Theorems.hex_5d.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumRatSection_proof_1f2dabfb1efd
import Theorems.hex_be.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_Numbers_proof_2e980415e0ce
import Theorems.hex_9e.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_VocabDivCycle_proof_3cb2a32c78c1
import Theorems.hex_89.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_VocabMultiHomogIdeal_proof_6afd59a7e16a
import Theorems.hex_4f.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_VocabMultiHomog_proof_8751c6dffe37
import Theorems.hex_db.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_Targets_FibreMultiHomog_proof_211e61af11a8
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open FibreDimB
namespace GroundTheory.Heights₂.Heights.ForSecondHalf
namespace FibreDimB
theorem _root_.solution : FibreDimStatement := by
  intro K _ ι _ K' _ ι' _ κ v P' d r G hv hP' hP
  refine ⟨⟨RingHom.ker_isPrime _,
    Targets.FibreMultiHomog.proof K ι K' ι' κ v P' G hv hP'.2.1.2.1, fun k => ?_⟩, ?_⟩
  · obtain ⟨i, hi⟩ := hP'.2.1.2.2 k.1
    refine ⟨i, fun h => hi ?_⟩
    rw [fibreIdeal, RingHom.mem_ker, aeval_X] at h
    rw [← G.genericFibre_ker_target, RingHom.mem_ker, aeval_X]
    exact h

  have hZ' : Function.Injective (algebraMap ℤ G.Φ') := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have hm : a ∈ P'.comap (C : ℤ →+* MRing ι') := by
      rw [Ideal.mem_comap, ← G.genericFibre_ker_target, RingHom.mem_ker, aeval_C, ha]
    rw [show P'.comap (C : ℤ →+* MRing ι') = ⊥ from hP'.2.2.1] at hm
    exact (Submodule.mem_bot ℤ).mp hm
  have hZ : Function.Injective (algebraMap ℤ G.Φ) := fun a b h =>
    hZ' (by simpa only [eq_intCast, map_intCast] using congrArg (algebraMap G.Φ G.Φ') h)

  set E := IntermediateField.adjoin G.Φ
    (Set.range fun q : (Σ k : FibreBlock κ, ι' k.1) => G.x' ⟨q.1.1, q.2⟩) with hEdef
  have hmem : ∀ q, G.x' q ∈ E := by
    intro q
    by_cases hq : q.1 ∈ Set.range κ
    · obtain ⟨q0, rfl⟩ := hv.2.2.2 q hq
      rw [G.compat]
      exact E.algebraMap_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨⟨⟨q.1, hq⟩, q.2⟩, rfl⟩
  let y' : (Σ k', ι' k') → E := fun q => ⟨G.x' q, hmem q⟩
  have hval : ∀ f : MRing ι', ((aeval y' f : E) : G.Φ') = aeval G.x' f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg => simp only [map_add, IntermediateField.coe_add, hf, hg]
    | mul_X f i hf => simp only [map_mul, IntermediateField.coe_mul, hf, aeval_X, y']
  have hkerE : RingHom.ker (aeval y' : MRing ι' →ₐ[ℤ] E) = P' := by
    ext f
    have h2 : f ∈ P' ↔ aeval G.x' f = 0 := by rw [← RingHom.mem_ker, G.genericFibre_ker_target]
    rw [RingHom.mem_ker, h2, ← hval]
    exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩
  have hZE : Function.Injective (algebraMap ℤ E) := fun a b h =>
    hZ' (by simpa using congrArg (fun z : E => (z : G.Φ')) h)

  have hkey : ∀ f : MRing ι, algebraMap G.Φ G.Φ' (aeval G.x f) = aeval G.x' (rename v f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f i hf => simp only [map_mul, hf, aeval_X, rename_X, G.compat]
  have hle : E.toSubfield ≤ Subfield.closure (Set.range G.x') := by
    rw [hEdef, IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
    · rintro _ ⟨c, rfl⟩
      obtain ⟨f, g, -, rfl⟩ := G.gen c
      rw [map_div₀, hkey, hkey]
      exact div_mem (aeval_mem_closure _ _) (aeval_mem_closure _ _)
    · rintro _ ⟨q, rfl⟩
      exact Subfield.subset_closure ⟨_, rfl⟩
  have hgenE : ∀ z : E, ∃ f g : MRing ι', z = aeval y' f / aeval y' g := by
    intro z
    obtain ⟨a, ha, b, hb, hab⟩ := (Subfield.mem_closure_iff).1 (hle z.2)
    have hsub : Subring.closure (Set.range G.x') ≤ (aeval G.x' : MRing ι' →ₐ[ℤ] G.Φ').range.toSubring :=
      Subring.closure_le.2 (by rintro _ ⟨q, rfl⟩; exact ⟨X q, aeval_X _ _⟩)
    obtain ⟨f, hf⟩ := hsub ha
    obtain ⟨g, hg⟩ := hsub hb
    refine ⟨f, g, Subtype.ext ?_⟩
    rw [IntermediateField.coe_div, hval, hval]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hf hg
    rw [hf, hg, hab]

  have tΦ : Algebra.trdeg ℤ G.Φ = Algebra.trdeg ℤ (MRing ι ⧸ imageZ v P') :=
    trdeg_eq_of_gen G.x _ G.ker_x hZ fun z => by
      obtain ⟨f, g, -, h⟩ := G.gen z
      exact ⟨f, g, h⟩
  have tE : Algebra.trdeg ℤ E = Algebra.trdeg ℤ (MRing ι' ⧸ P') :=
    trdeg_eq_of_gen y' _ hkerE hZE hgenE
  obtain ⟨a, ha, ha1⟩ := trdeg_of_isArithVar hP
  obtain ⟨b, hb, hb1⟩ := trdeg_of_isArithVar hP'
  have : FaithfulSMul ℤ G.Φ := (faithfulSMul_iff_algebraMap_injective _ _).2 hZ
  have : FaithfulSMul G.Φ E := (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap G.Φ E).injective
  have hadd := trdeg_add_eq ℤ G.Φ (A := E)
  rw [tΦ, ha, tE, hb] at hadd
  have hc : Fintype.card (FibreBlock κ) + Fintype.card K = Fintype.card K' := by
    simp only [← Nat.card_eq_fintype_card]
    have h1 := Set.ncard_add_ncard_compl (Set.range κ)
    rw [Set.ncard_range_of_injective hv.1, add_comm] at h1
    exact h1
  have hlt : Algebra.trdeg G.Φ E < Cardinal.aleph0 :=
    lt_of_le_of_lt (le_add_self.trans_eq hadd) (Cardinal.natCast_lt_aleph0)
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hlt
  rw [hm] at hadd
  have hm' : a + m = b := by exact_mod_cast hadd
  have hmr : m = r + Fintype.card (FibreBlock κ) := by omega
  rw [fibreIdeal, Inter.EvalKerKrullDim.proof (FibreBlock κ) (fibreIdx ι' κ) G.Φ G.Φ']
  rw [show IntermediateField.adjoin G.Φ
      (Set.range fun q : (Σ k : FibreBlock κ, ι' k.1) => G.x' ⟨q.1.1, q.2⟩) = E from hEdef.symm, hm, hmr]
  simp
end FibreDimB
end GroundTheory.Heights₂.Heights.ForSecondHalf
