-- Prove2me | solution 1 for GlobalTheory.BpfUniform.exists_weight_of_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:36:09.930989+00:00
-- url     : https://prove2.me/submissions/9071dfac-0512-4efb-a2c7-eeeeb3977f76

import Mathlib
import Definitions.hex_1c.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntFormsSubset
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_37.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFormsFiniteDimensionalOf
import Definitions.hex_42.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicCuspSectionsLeSpanAlgebraicCuspForms
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemHolSubIff
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_3f.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FramedPointEvalNaturalWeightScaling
import Definitions.hex_8c.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFiniteIntegralChartCoverFlagSpace
import Definitions.hex_c2.hex_91.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsGlobalModelGoodLevelAllPrimes
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_90.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_BddSecCuspCongr
import Definitions.hex_56.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsEvenSecEvRNeZero
import Definitions.hex_39.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_CuspAndSupCLeOfBounded
import Definitions.hex_f6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_OrthonormalFramesBoundedOfDefinite
import Definitions.hex_d3.hex_b0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_SupAtUnit
import Definitions.hex_f4.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_PointAssembly_Frames
import Definitions.hex_c3.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthonormalFlagTranslateHolds
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_4a.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeightOfPointwise
import Theorems.hex_2a.hex_ca.Thm_GlobalTheory_BpfUniform_exists_finite_subfamily
import Theorems.hex_4c.hex_ba.Thm_GlobalTheory_BpfUniform_laU_one
import Theorems.hex_05.hex_12.Thm_GlobalTheory_BpfUniform_pow_mem_holSub0
import Theorems.hex_56.hex_ea.Thm_GlobalTheory_BpfUniform_exists_scalar_ne_zero
import Theorems.hex_bf.hex_d8.Thm_GlobalTheory_BpfUniform_holSub0_le_span_one
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_b1.hex_ef.Thm_Formalism_L2_PjFree_cusp_le_sec
import Theorems.hex_e3.hex_5f.Thm_Formalism_L2_PjFree_mem_cusp
import Theorems.hex_35.hex_92.Thm_Formalism_L2_Pj_cusp_le_sec
import Theorems.hex_aa.hex_20.Thm_Formalism_L2_Pj_mem_cusp
import Theorems.hex_97.hex_8f.Thm_Formalism_L2_Pj_rdU_mem_offZero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_0d.hex_20.Thm_GlobalTheory_AffineThickening_IsCoboundary_add
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_AffineThickening_Lifts_add
import Theorems.hex_1e.hex_7c.Thm_GlobalTheory_AmpleBasis_Extends_add
import Theorems.hex_de.hex_81.Thm_GlobalTheory_ArcQ_evR_frBor_of_isDomain
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_42.hex_82.Thm_GlobalTheory_EndOnTorsion_IsLocus_add
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_5a.hex_05.Thm_GlobalTheory_Ex_Arch_Dict_IsPt_add
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_FullSpread_GeomAt_push
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_67.hex_52.Thm_GlobalTheory_KS_IsCob_add
import Theorems.hex_37.hex_05.Thm_GlobalTheory_MatchTerm_Cl_add
import Theorems.hex_96.hex_17.Thm_GlobalTheory_ModFam_IsLev_push
import Theorems.hex_8b.hex_91.Thm_GlobalTheory_MultiHilbert_EventuallyPoly_add
import Theorems.hex_fe.hex_74.Thm_GlobalTheory_PerfectPairing_Val_mul_left
import Theorems.hex_ef.hex_10.Thm_GlobalTheory_PerfectPairing_Val_mul_right
import Theorems.hex_e4.hex_30.Thm_GlobalTheory_PinNum_numerics_of_pins
import Theorems.hex_37.hex_7a.Thm_GlobalTheory_Reg_evLaws_genFr_atlas
import Theorems.hex_9f.hex_f2.Thm_GlobalTheory_Reg_modelAt_and_nonempty_global_model
import Theorems.hex_36.hex_a7.Thm_GlobalTheory_SW_KernSum_Tame_add
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_3a.hex_de.Thm_GlobalTheory_ThetaCone_isPrime
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_12.hex_17.Thm_GlobalTheory_ThetaFn_IsFnT_add
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push
import Theorems.hex_8c.hex_65.Thm_GlobalTheory_UU_CubWeil_mul_left
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_3a.hex_52.Thm_GlobalTheory_UnivBasisMove_Rel_add
import Theorems.hex_b5.hex_14.Thm_GlobalTheory_Up_BlockConst_add
import Theorems.hex_da.hex_85.Thm_GlobalTheory_VolBasic_Eff_add
import Theorems.hex_88.hex_7d.Thm_GlobalTheory_VolPoly_IsSec_add
import Theorems.hex_f5.hex_ff.Thm_GlobalTheory_ZH_PowSec_Reg_add
import Theorems.hex_09.hex_37.Thm_GlobalTheory_ZH_SecValue_ValM_add
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_60.Thm_GlobalTheory_ZH_TwSec_IsProd_add
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.CoverRead GlobalTheory.Member GlobalTheory.CompRat GlobalTheory.FinalJoin
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.BpfUniform
set_option maxHeartbeats 1000000
namespace GlobalTheory.BpfUniform
theorem _root_.solution
    (hP : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r), 0 < X.p0 → X.p0 < r → (∀ n : ℕ, Even n → ∀ γ ∈ X.Γ, X.χ (fun (τ : X.Ψ) (j : Fin r) => if X.p0 ≤ (j : ℕ) then ((n / 2 : ℕ) : ℤ) else -((n / 2 : ℕ) : ℤ)) γ = 1) → ∀ y ∈ X.dom, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < n ∧ Even n ∧ ∃ P ∈ X.SS (fun (τ : X.Ψ) (j : Fin r) => if X.p0 ≤ (j : ℕ) then ((n / 2 : ℕ) : ℤ) else -((n / 2 : ℕ) : ℤ)), P y ≠ 0) :
    ∀ (D : D7) (T : CoreJ D), LawsJ T → ∀ j, Formalism.L2.Pj.InR D j → ∀ σ : T.Q.c.F →+* ℂ, GoodEmb T.Q.c σ → ∃ (b : (D.host.E →+* ℂ) × ℕ → ℕ) (m : ℕ), Dom b m ∧ LastPos (T.Q.Dw j) b ∧ 4 * (Module.finrank ℚ D.host.E * D.R.r) + 4 ≤ m ∧ ∀ k, ∀ x ∈ ((T.U j σ).X k).dom, ∃ P ∈ Formalism.L2.Pj.holSub0 (T.U j σ).X (laU (T.U j σ) b m), P k x ≠ 0 := by
  intro D T h j hj σ hσ
  classical
  set B : ℕ := 4 * (Module.finrank ℚ D.host.E * D.R.r) + 4 with hB
  have hU := h.unf j hj σ hσ
  have hrd : ∀ (f : T.R j) k (x : ((T.U j σ).X k).dom),
      rdU (T.U j σ) f k x.1 = toC (evR (T.Q.Xo j) T.Q.c f ((T.U j σ).un k x)) := fun f k x => dif_pos x.2

  have hpt : ∀ k (x : ((T.U j σ).X k).dom), ∃ n, Even n ∧ B ≤ n ∧ ∃ f ∈ T.cuspA j (fun _ => 1) n,
      rdU (T.U j σ) f k x.1 ≠ 0 := by
    intro k x
    obtain ⟨n, hn, he, Q, hQ, hQx⟩ := exists_scalar_ne_zero hP (T.U j σ) hU
      (fun n hn k => h.chiTriv j hj σ hσ 0 n ⟨fun _ => antitone_const, hn⟩ k) k x.1 x.2
    have hQ' := pow_mem_holSub0 (T.U j σ) he hQ (B + 1)
    have hge : B + 1 + 1 ≤ (B + 1 + 1) * n := Nat.le_mul_of_pos_right _ hn
    obtain ⟨m, hm⟩ : ∃ m, (B + 1 + 1) * n = m + 2 := ⟨(B + 1 + 1) * n - 2, by omega⟩
    have hme : Even m := by
      have h2 : Even (m + 2) := hm ▸ he.mul_left _
      exact (Nat.even_add.1 h2).2 even_two
    rw [hm, ← laU_one] at hQ'
    have hs := holSub0_le_span_one D T h j hj σ hσ m hme (by omega) hQ'
    refine ⟨m, hme, by omega, ?_⟩
    by_contra hcon
    push Not at hcon
    let ev : FDSec (T.U j σ).X →ₗ[ℂ] ℂ :=
      { toFun := fun P => P k x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hle : Submodule.span ℂ (rdU (T.U j σ) '' (T.cuspA j (fun _ => 1) m : Set (T.R j))) ≤ LinearMap.ker ev := by
      rw [Submodule.span_le]
      rintro _ ⟨f, hf, rfl⟩
      exact hcon f hf
    have h0 : (Q k x.1) ^ (B + 1 + 1) = 0 := hle hs
    exact hQx (pow_eq_zero_iff (by omega) |>.1 h0)
  choose n hne hnB f hf hfx using hpt
  have hE := (GlobalTheory.Reg.evLaws_genFr_atlas _ _ _ _ (T.Q.Xo j) T.Q.c).1
  have hsec : ∀ k x, f k x ∈ sec (T.Q.Xo j) T.Q.c (fun _ => 1) (n k x) := fun k x => cusp_le_sec _ _ _ _ _ (hf k x)
  obtain ⟨hg, hA, -, -, -, -, hpq⟩ := GlobalTheory.PinNum.numerics_of_pins D T.Q h.pins
  have hM := (GlobalTheory.Reg.modelAt_and_nonempty_global_model _ _ _ _ (T.Q.Xo j) T.Q.c
    (by rw [(hpq j hj).1]; exact (hpq j hj).2.1) hg hA).1
  obtain ⟨la⟩ : Nonempty (HeightOneSpectrum (𝓞 T.Q.c.F)) := by
    obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 T.Q.c.F)
    exact ⟨⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField _)⟩⟩
  haveI : IsDomain (CAt σ) := inferInstanceAs (IsDomain ℂ)
  obtain ⟨s, hs, hsz⟩ := exists_finite_subfamily la (hM la) σ (ι := Σ k, ((T.U j σ).X k).dom)
    (fun _ _ => 1) (fun p => n p.1 p.2) (fun p => f p.1 p.2) (fun p => hsec p.1 p.2) (fun z => by
      obtain ⟨k, x, t, ht⟩ := hU.2.2.1 z
      refine ⟨⟨k, x⟩, ?_⟩
      rw [GlobalTheory.ArcQ.evR_frBor_of_isDomain hE (hsec k x) t _ z ht]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun c _ => pow_ne_zero _ (t c).ne_zero) fun h0 => ?_
      apply hfx k x
      rw [hrd, h0]
      rfl)

  set L : ℕ := (B + 2) * 2 * ∏ p ∈ hs.toFinset, (n p.1 p.2 + 2) with hL
  have hprod : 0 < ∏ p ∈ hs.toFinset, (n p.1 p.2 + 2) := Finset.prod_pos fun _ _ => by omega
  have hLB : (B + 2) * 2 ≤ L := Nat.le_mul_of_pos_right _ hprod
  have hLe : Even L := (even_two.mul_left _).mul_right _
  obtain ⟨m, hm⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
  have hme : Even m := (Nat.even_add.1 (hm ▸ hLe)).2 even_two
  refine ⟨fun _ => 1, m, ⟨fun _ => antitone_const, hme⟩, fun _ _ _ => Nat.one_pos, by omega, fun k x hx => ?_⟩
  obtain ⟨p, hp, hpz⟩ := hsz ((T.U j σ).un k ⟨x, hx⟩)
  obtain ⟨e, he⟩ : n p.1 p.2 + 2 ∣ L :=
    Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (hs.mem_toFinset.2 hp)) _
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := by
    rcases e with _ | e
    · omega
    · exact ⟨e, rfl⟩
  have hmem : rdU (T.U j σ) (f p.1 p.2) ∈ Formalism.L2.Pj.holSub0 (T.U j σ).X (laU (T.U j σ) 0 (n p.1 p.2 + 2)) := by
    rw [← laU_one]
    exact ⟨((mem_cusp _ _ _ _ _ _).1 (hf p.1 p.2)).2 σ hσ, rdU_mem_offZero _ _⟩
  have hpw := pow_mem_holSub0 (T.U j σ) ((hne p.1 p.2).add even_two) hmem e
  rw [mul_comm, ← he, hm, ← laU_one] at hpw
  refine ⟨_, hpw, ?_⟩
  show (rdU (T.U j σ) (f p.1 p.2) k x) ^ (e + 1) ≠ 0
  refine pow_ne_zero _ ?_
  rw [hrd _ k ⟨x, hx⟩]
  exact hpz
end GlobalTheory.BpfUniform
