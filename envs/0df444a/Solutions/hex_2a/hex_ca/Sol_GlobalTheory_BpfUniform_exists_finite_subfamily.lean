-- Prove2me | solution 1 for GlobalTheory.BpfUniform.exists_finite_subfamily
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:08:34.630484+00:00
-- url     : https://prove2.me/submissions/2cef346b-1a5b-4b39-8902-f408148f7f57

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
import Theorems.hex_96.hex_6d.Thm_GlobalTheory_BpfUniform_exists_complex_zero
import Theorems.hex_4a.hex_66.Thm_GlobalTheory_BpfUniform_exists_finset_span_eq_top
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_de.hex_81.Thm_GlobalTheory_ArcQ_evR_frBor_of_isDomain
import Theorems.hex_70.hex_23.Thm_GlobalTheory_ArcQ_evR_natural_weight_scaling
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_FullSpread_GeomAt_push
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_96.hex_17.Thm_GlobalTheory_ModFam_IsLev_push
import Theorems.hex_37.hex_7a.Thm_GlobalTheory_Reg_evLaws_genFr_atlas
import Theorems.hex_ac.hex_42.Thm_GlobalTheory_Reg_exists_finite_pchart_cover
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all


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
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace GlobalTheory.BpfUniform
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E]
    {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
    (la : HeightOneSpectrum (𝓞 c.F)) (hM : GlobalTheory.Reg.ModelAt Xo c la) (σ : c.F →+* ℂ) {ι : Type}
    (a : ι → (E →+* ℂ) × ℕ → ℕ) (n : ι → ℕ) (f : ι → Rul Xo c) (hf : ∀ i, f i ∈ sec Xo c (a i) (n i))
    (hnz : ∀ z : FrPt Xo c (CAt σ), ∃ i, evR Xo c (f i) z ≠ 0) :
    ∃ s : Set ι, s.Finite ∧ ∀ z : FrPt Xo c (CAt σ), ∃ i ∈ s, evR Xo c (f i) z ≠ 0 := by
  obtain ⟨hE, -, -⟩ := GlobalTheory.Reg.evLaws_genFr_atlas E H Dw l Xo c
  obtain ⟨Y, hP⟩ := hM
  obtain ⟨J, hJ, P, hC⟩ := GlobalTheory.Reg.exists_finite_pchart_cover GlobalTheory.abelianSchemeLaws_all.2.secTwist E H Dw l Xo c
    hE.bc (la.valuation c.F).valuationSubring Y hP
  have hev := fun i => GlobalTheory.ArcQ.evR_natural_weight_scaling E H Dw l Xo c hE (a i) (n i) (f i) (hf i)
  have htop : ∀ (p : Σ j : J, ((P j).es : Set (P j).Ω)),
      Ideal.span (Set.range fun i => (evR Xo c (f i) ((P p.1).y p.2.1 p.2.2) : (P p.1).R p.2.1)) = ⊤ := by
    rintro ⟨j, e, he⟩
    by_contra hne
    haveI := (P j).sm e he
    obtain ⟨ψ, hψ⟩ := exists_complex_zero σ _ hne
    obtain ⟨z, hz⟩ := hE.bc _ (CAt σ) ψ ((P j).y e he)
    obtain ⟨i, hi⟩ := hnz z
    apply hi
    rw [(hev i _).1 _ ψ _ _ hz]
    exact hψ _ (Ideal.subset_span ⟨i, rfl⟩)
  choose s hs using fun p => exists_finset_span_eq_top _ (htop p)
  refine ⟨⋃ p, (s p : Set ι), Set.finite_iUnion fun p => (s p).finite_toSet, fun y => ?_⟩
  letI : Field (CAt σ) := inferInstanceAs (Field ℂ)
  obtain ⟨j, e, he, ψ, z, t, -, hz, hb⟩ := hC (CAt σ) ⊤ (fun _ => trivial) y
  by_contra hcon
  push Not at hcon
  have hle : Ideal.span ((fun i => (evR Xo c (f i) ((P j).y e he) : (P j).R e)) '' (s ⟨j, e, he⟩ : Set ι)) ≤
      RingHom.ker ψ := by
    rw [Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    show ψ _ = 0
    rw [← (hev i _).1 _ ψ _ _ hz, GlobalTheory.ArcQ.evR_frBor_of_isDomain hE (hf i) t y z hb,
      hcon i (Set.mem_iUnion.2 ⟨⟨j, e, he⟩, hi⟩), mul_zero]
  rw [hs ⟨j, e, he⟩] at hle
  have h1 : ψ 1 = 0 := hle Submodule.mem_top
  rw [map_one] at h1
  exact one_ne_zero h1
end GlobalTheory.BpfUniform
