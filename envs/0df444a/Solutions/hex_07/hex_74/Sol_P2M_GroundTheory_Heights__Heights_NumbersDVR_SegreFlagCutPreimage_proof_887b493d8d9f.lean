-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutPreimage_proof_887b493d8d9f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:20:47.262994+00:00
-- url     : https://prove2.me/submissions/fcbb36bd-2766-4549-8fce-e1752ca30f7e

import Mathlib
import Definitions.hex_b7.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutPreimage
import Definitions.hex_4e.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutLiesOver
import Definitions.hex_ab.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutChartSectionTools
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_8b.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwistedDualGensExpress
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutPreimage
import Theorems.hex_e8.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutPreimage_sub_mem_of_homog_010ed5d27fa1
import Theorems.hex_03.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutPreimage_express_family_98f6b81500e5
import Theorems.hex_3b.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutPreimage_core_79ac0efb0fa9
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_cb.hex_66.Thm_GroundTheory_Arith_Toric_LowerBound_sum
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
import Theorems.hex_07.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_AssociatedMultiHomogPrime_proof_749a219c930b
import Theorems.hex_57.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlockAdjoinPrime_proof_5bce0e875870
import Theorems.hex_f2.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ColonMultiHomog_proof_89514dc80a8c
import Theorems.hex_9c.hex_66.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ConservationOfNumberLE_proof_387d54420c16
import Theorems.hex_26.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ConservationOfNumber_proof_6bf074de633c
import Theorems.hex_51.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutByEffectiveDivisor_proof_d4a5ba733edb
import Theorems.hex_79.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutByForm_proof_b44260dcf444
import Theorems.hex_54.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutPieces_proof_0d2ae38a67a0
import Theorems.hex_12.hex_16.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTClosure_proof_64088810f424
import Theorems.hex_13.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTEventuallyConst_proof_42eb709a2798
import Theorems.hex_1d.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTOfUnitSteps_proof_41122ca94b7b
import Theorems.hex_f9.hex_17.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DiffStepExpansion_proof_58c438165979
import Theorems.hex_e8.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DimStrictDrop_proof_15777780f510
import Theorems.hex_1a.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DivCycleFiniteSupport_proof_010201f3d63e
import Theorems.hex_80.hex_90.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DivCycleMul_proof_5282581d8898
import Theorems.hex_cb.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_EffectiveCase_proof_2840aa95fc22
import Theorems.hex_53.hex_11.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_EffectiveShift_proof_646ba4495f03
import Theorems.hex_09.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_EventualValueFacts_proof_11bc4474d04d
import Theorems.hex_11.hex_72.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiltrationStepHilb_proof_9860939069fd
import Theorems.hex_cb.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiltrationStepLength_proof_86d6f2aa590e
import Theorems.hex_88.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericCycleCorresp_proof_721ec022f47c
import Theorems.hex_5e.hex_24.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericDimBound_proof_f8c74c67c7b2
import Theorems.hex_1e.hex_35.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericFibProps_proof_2daf7a7447fa
import Theorems.hex_d5.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericPieceRank_proof_7cb93377162e
import Theorems.hex_88.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericProjClosureDivisor_chartMonoZ_homog_94b18e153b90
import Theorems.hex_5e.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericProjClosureDivisor_express_forms_e96e5190c062
import Theorems.hex_5c.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericProjClosureDivisor_mem_of_homog_344f22dd36be
import Theorems.hex_4e.hex_01.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericProjClosureDivisor_proof_18c0626f7a7a
import Theorems.hex_ad.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GradedPieceFree_proof_1de8e556616d
import Theorems.hex_8f.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GradedPieceQuot_proof_ce5357543371
import Theorems.hex_a3.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbDegBound_proof_217df29a6fd6
import Theorems.hex_79.hex_05.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbFnCut_proof_a651fe2909d2
import Theorems.hex_51.hex_47.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbFnVanishBlock_proof_30f55825ab61
import Theorems.hex_df.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumAddFirst_proof_325536bdb97b
import Theorems.hex_5e.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumAssoc_proof_dc97b3a45d1b
import Theorems.hex_5e.hex_88.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumOfFiltration_proof_3beeaac7352f
import Theorems.hex_a3.hex_99.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumVanish_proof_7f139f099c8c
import Theorems.hex_0d.hex_68.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MaximalIdealHeightFG_proof_60a444887d99
import Theorems.hex_06.hex_57.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MinimalPrimeMultiHomog_proof_00f169244e2b
import Theorems.hex_ca.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MixedDiffLinear_proof_c8fa9d60a210
import Theorems.hex_41.hex_40.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultAtPrimeAtMinimal_proof_af70a5a37a53
import Theorems.hex_62.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultiHomogPrimeCriterion_proof_5052a3ab7930
import Theorems.hex_7f.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PairCocycle_proof_17efe15c2763
import Theorems.hex_c0.hex_34.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberExpansionIndependence_proof_d4ed5547ffa0
import Theorems.hex_21.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrimeFiltration_proof_b2d01b14f6ac
import Theorems.hex_c6.hex_16.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_RelevantDimGe_proof_edf5b5ec95d4
import Theorems.hex_31.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_Representative_proof_61b56da860aa
import Theorems.hex_0d.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutForms_proof_c5cebb6cc551
import Theorems.hex_b4.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ShiftByUniformiser_proof_6c6707f798bb
import Theorems.hex_94.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialCycleEval_proof_017382fa96cd
import Theorems.hex_23.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialDimBound_proof_548075edbce9
import Theorems.hex_27.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealCorresp_proof_bd738eb41ba7
import Theorems.hex_77.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealMultiHomog_proof_41306882bd1b
import Theorems.hex_79.hex_79.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealSurj_proof_5a2bf0b15861
import Theorems.hex_32.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialMultAt_proof_48501fc8ffc0
import Theorems.hex_70.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialPieceRank_proof_72f9ec9b0a7a
import Theorems.hex_1c.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialQuotDim_proof_5536281ab8d6
import Theorems.hex_0c.hex_05.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SupSpanMultiHomog_proof_861d53cbe2c3
import Theorems.hex_07.hex_32.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_TopDimMinimal_proof_02dfc18e0d04
import Theorems.hex_20.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_TwistedDualGensExpress_proof_3bf0a19a84b7
import Theorems.hex_fc.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_UniformiserCase_proof_3d83087b97ab
import Theorems.hex_4c.hex_02.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_VerticalDivisorsCommute_proof_79421367f623
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GenericProjClosureDivisor SegreFlagCutChartSection
noncomputable section
set_option linter.unusedSectionVars false
open SegreFlagCutPreimage
namespace GroundTheory.Heights₂.Heights.NumbersDVR
namespace SegreFlagCutPreimage
theorem _root_.solution : SegreFlagCutPreimage.Statement := by
  intro O _ _ _ ϖ hϖ Ω _ _ K _ _ ι _ y d hV N E _ _ B B' hB w w' x x' f₀ g₀ hfl M M' a₀ a₀' φ φ' hφ hφ'
    Φ _ _ _ _ e t ht k hk W hW hWr hPW hϖW
  classical
  have hexp := TwistedDualGensExpress.proof

  obtain ⟨c, hc⟩ : ∃ c : ∀ j, ι j,
      ∀ j, (X ⟨some (some j), c j⟩ : MRing (bundleIdx (bundleIdx ι M) M') O) ∉ W :=
    ⟨fun j => (hWr (some (some j))).choose, fun j => (hWr (some (some j))).choose_spec⟩
  obtain ⟨l₀, hl₀⟩ := hWr none
  have nz : ∀ j, y ⟨j, c j⟩ ≠ 0 := by
    intro j h0
    refine hc j (hPW (mem_of_homog (isWeightedHomogeneous_X O _ _) ?_))
    rw [aeval_X]
    show algebraMap Ω Φ (y ⟨j, c j⟩) = 0
    rw [h0, map_zero]
  have hyc : segreVec y c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => nz j
  have hmono : ∀ (n : ℕ) (α : K → ℕ), (C (ϖ ^ n) * chartMonoZ O M M' c α) ∉ W := by
    intro n α hm
    rcases hW.mem_or_mem hm with h | h
    · rw [map_pow] at h
      exact hϖW (hW.mem_of_pow_mem n h)
    · obtain ⟨j, -, hj⟩ := Ideal.IsPrime.prod_mem_iff.mp h
      exact hc j (hW.mem_of_pow_mem _ hj)

  choose nI rI hrI hxI using fun i : Fin M => hexp O ϖ Ω K ι y N E B' B
    (fun c hc => ⟨(hB c hc).2, (hB c hc).1⟩) a₀' a₀ M' M φ' φ hφ' hφ c hyc i
  set n := ∑ i, nI i with hn
  have hle : ∀ i, nI i ≤ n := fun i =>
    Finset.single_le_sum (f := nI) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hxU : ∀ i, algebraMap O Ω ϖ ^ n • φ i =
      ∑ l, ((algebraMap O Ω ϖ ^ (n - nI i) * rI i l) * ∏ j, y ⟨j, c j⟩ ^ (a₀ j - a₀' j)) • φ' l := by
    intro i
    have h := congrArg (fun v => algebraMap O Ω ϖ ^ (n - nI i) • v) (hxI i)
    simp only [smul_smul, ← pow_add, Nat.sub_add_cancel (hle i), Finset.smul_sum] at h
    rw [h]
    exact Finset.sum_congr rfl fun l _ => by rw [mul_assoc]
  have hr' : ∀ i l, algebraMap O Ω ϖ ^ (n - nI i) * rI i l ∈ chartRing O (segreVec y) c := fun i l =>
    mul_mem (pow_mem (Subalgebra.algebraMap_mem _ ϖ) _) (hrI i l)
  obtain ⟨bG, bH, G, hG, hdeg, hval⟩ := express_family (O := O) (M := M) (M' := M') (Φ := Φ) y w φ φ' c hyc ϖ
    φ' φ a₀' a₀ n _ hr' hxU

  obtain ⟨n', r'', hr'', hx''⟩ := hexp O ϖ Ω K ι y N E B B' hB a₀ a₀' M M' φ φ' hφ hφ' c hyc l₀
  obtain ⟨bG', bH', G', hG', hdeg', hval'⟩ := express_forms (M := M) (M' := M') y w φ φ'
    (flagCoord w e t (k + 1)) c hyc ϖ φ (φ' l₀) a₀ a₀' n' r'' hr'' hx''
  obtain ⟨L, hLdef⟩ : ∃ L : Fin M → MRing (bundleIdx (bundleIdx ι M) M') O,
      ∀ i, L i = ∑ l, X (⟨none, l⟩ : Σ o, bundleIdx (bundleIdx ι M) M' o) * G i l := ⟨_, fun _ => rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ : Option (Option K) → ℕ, δ = Pi.single none 1 + vdeg bG := ⟨_, rfl⟩
  have hL : ∀ i, _root_.GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog (L i) δ := fun i => by
    rw [hLdef, hδdef]
    exact IsWeightedHomogeneous.sum _ _ _ fun l _ => (isWeightedHomogeneous_X O
      (blockWeight (bundleIdx (bundleIdx ι M) M')) (⟨none, l⟩ : Σ o, bundleIdx (bundleIdx ι M) M' o)).mul (hG i l)
  have hLval : ∀ (s : Fin N → Φ) i, aeval (pairProjCoord y w φ φ' s) (L i) =
      aeval (pairProjCoord y w φ φ' s) (C (ϖ ^ n) * chartMonoZ O M M' c bH) * genVal w s (φ i) := by
    intro s i
    rw [hval s i, hLdef, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, aeval_X, mul_comm]
    rfl

  have hsum : ∑ i, L i * G' i - X ⟨none, l₀⟩ * (C (ϖ ^ n') * chartMonoZ O M M' c bH') *
      (C (ϖ ^ n) * chartMonoZ O M M' c bH) ∈
      pointIdeal O (flagClosurePt y w e φ φ' t (k + 1)) := by
    refine sub_mem_of_homog (b := δ + vdeg bG')
      (IsWeightedHomogeneous.sum _ _ _ fun i _ => (hL i).mul (hG' i)) ?_ ?_
    · have h1 := ((isWeightedHomogeneous_X O (blockWeight (bundleIdx (bundleIdx ι M) M'))
        (⟨none, l₀⟩ : Σ o, bundleIdx (bundleIdx ι M) M' o)).mul ((isWeightedHomogeneous_C _ (ϖ ^ n')).mul
          (chartMonoZ_homog (O := O) (M := M) (M' := M') c bH'))).mul
        ((isWeightedHomogeneous_C _ (ϖ ^ n)).mul (chartMonoZ_homog (O := O) (M := M) (M' := M') c bH))
      have hd : δ + vdeg bG' = blockWeight (bundleIdx (bundleIdx ι M) M')
          (⟨none, l₀⟩ : Σ o, bundleIdx (bundleIdx ι M) M' o) + (0 + vdeg bH') + (0 + vdeg bH) := by
        rw [hδdef]
        funext o
        rcases o with _ | _ | j
        · simp [vdeg, blockWeight]
        · simp [vdeg, blockWeight]
        · simp [vdeg, blockWeight]
          have := hdeg j
          have := hdeg' j
          omega
      rw [_root_.GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog, hd]
      exact h1
    · show aeval (pairProjCoord y w φ φ' (flagCoord w e t (k + 1))) _ =
        aeval (pairProjCoord y w φ φ' (flagCoord w e t (k + 1))) _
      have hterm : ∀ i, aeval (pairProjCoord y w φ φ' (flagCoord w e t (k + 1))) (L i * G' i) =
          aeval (pairProjCoord y w φ φ' (flagCoord w e t (k + 1))) (C (ϖ ^ n) * chartMonoZ O M M' c bH) *
            (aeval (pairProjCoord y w φ φ' (flagCoord w e t (k + 1))) (G' i) *
              genVal w (flagCoord w e t (k + 1)) (φ i)) := by
        intro i
        rw [map_mul, hLval]
        ring
      rw [map_sum, Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum, ← hval']
      simp only [map_mul, aeval_X]
      change _ = genVal w (flagCoord w e t (k + 1)) (φ' l₀) * (_ * _) * (_ * _)
      ring
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, L i₀ ∉ W := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    have h1 : ∑ i, L i * G' i ∈ W := W.sum_mem fun i _ => W.mul_mem_right _ (hall i)
    have h2 := W.sub_mem h1 (hPW hsum)
    rw [sub_sub_cancel] at h2
    rcases hW.mem_or_mem h2 with h3 | h3
    · rcases hW.mem_or_mem h3 with h4 | h4
      · exact hl₀ h4
      · exact hmono n' bH' h4
    · exact hmono n bH h3
  refine ⟨L i₀, hi₀, ?_⟩
  refine core (flagClosurePt y w e φ φ' t (k + 1)) (flagClosurePt y w e φ φ' t k) L
    (C (ϖ ^ n) * chartMonoZ O M M' c bH) δ ?_ hL ?_ i₀ ?_
  · simp [hδdef, vdeg]
  · intro i
    exact hLval (flagCoord w e t k) i
  · intro i
    refine sub_mem_of_homog (b := δ + Pi.single (some none) 1) ((hL i₀).mul (isWeightedHomogeneous_X O _ _)) ?_ ?_
    · rw [add_comm]
      exact (isWeightedHomogeneous_X O _ _).mul (hL i)
    · show aeval (pairProjCoord y w φ φ' (flagCoord w e t (k + 1))) _ =
        aeval (pairProjCoord y w φ φ' (flagCoord w e t (k + 1))) _
      rw [map_mul, map_mul, hLval, hLval, aeval_X, aeval_X]
      change _ * genVal w _ (φ i) = genVal w _ (φ i₀) * _
      ring
end SegreFlagCutPreimage
end GroundTheory.Heights₂.Heights.NumbersDVR
