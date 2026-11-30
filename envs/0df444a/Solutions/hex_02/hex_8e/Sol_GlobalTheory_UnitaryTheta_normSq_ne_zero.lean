-- Prove2me | solution 1 for GlobalTheory.UnitaryTheta.normSq_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:31:24.449365+00:00
-- url     : https://prove2.me/submissions/309e9102-1a2f-402f-878b-63eca4c9de63

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_7d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAddHaarMeasurePi
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationIntertwinerUnitary
import Definitions.hex_06.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdmissibleCharactersExist
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_49.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordsAlongOrthonormalRealSubfieldBasis
import Definitions.hex_3f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthoProductThetaMemThetaSpaceOfLattice
import Definitions.hex_37.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeanSquareOrthoProductThetaEqProd
import Definitions.hex_94.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeisenbergReproducingKernelSumSpec
import Definitions.hex_f1.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PhDetMulIntegral
import Definitions.hex_5c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralHeisKerSumDiag
import Definitions.hex_5d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaPullbackConstantSqEqDet
import Theorems.hex_eb.hex_f9.Thm_GlobalTheory_UnitaryTheta_exists_bounded_domain
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_09.hex_35.Thm_GlobalTheory_NormSum_Pair_sq_nonneg
import Theorems.hex_89.hex_bc.Thm_GlobalTheory_ThetaInter_continuous_rho
import Theorems.hex_2f.hex_bf.Thm_GlobalTheory_ThetaInter_discrete_of_selfDual
import Theorems.hex_62.hex_ee.Thm_GlobalTheory_ThetaInter_exists_basis
import Theorems.hex_a1.hex_a1.Thm_GlobalTheory_ThetaInter_isHerm_sesqOf
import Theorems.hex_24.hex_51.Thm_GlobalTheory_ThetaInter_klat_facts
import Theorems.hex_5b.hex_f1.Thm_GlobalTheory_ThetaInter_mean_eq
import Theorems.hex_77.hex_f6.Thm_GlobalTheory_ThetaInter_rho_add_of_fixed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitaryTheta
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum MeasureTheory
open scoped BigOperators
namespace GlobalTheory.UnitaryTheta
theorem _root_.solution (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (hC : Crv D cc δ) {N N' : ℕ}
    {A : AddSubgroup (VC D N N')} (hA : KLat D (tor0 D cc δ) A) {G : VC D N N' → ℂ}
    (hG : G ∈ ThSp D (tor0 D cc δ) A) (hne : G ≠ 0) : normSq D (tor0 D cc δ) A G ≠ 0 := by
  obtain ⟨hfg, hsp, hd, hs⟩ := GlobalTheory.ThetaInter.klat_facts hC hA
  have hH := GlobalTheory.ThetaInter.isHerm_sesqOf D (tor0 D cc δ) N N'
  have hdisc := GlobalTheory.ThetaInter.discrete_of_selfDual hH hd hfg
  have : Countable A := countable_of_Lindelof_of_discrete
  obtain ⟨n, b, hb⟩ := GlobalTheory.ThetaInter.exists_basis hdisc hsp
  have hFd := exists_bounded_domain volume b hb
  set f := GlobalTheory.ThetaInter.rho (GlobalTheory.ThetaInter.sesqOf D (tor0 D cc δ) N N') G with hf
  have hper : ∀ x ∈ A, ∀ z, f (z + x) = f z := fun x hx z =>
    GlobalTheory.ThetaInter.rho_add_of_fixed hH hs hG.2 hx z
  have hcont : Continuous f := GlobalTheory.ThetaInter.continuous_rho hH hG.1.continuous
  have hnn : ∀ z, 0 ≤ f z := fun z => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  change GlobalTheory.ThetaInter.mean volume A f ≠ 0
  rw [GlobalTheory.ThetaInter.mean_eq volume b hb hper, setAverage_eq, smul_eq_mul]
  have hbd := ZSpan.fundamentalDomain_isBounded b
  refine mul_ne_zero (inv_ne_zero (ENNReal.toReal_pos (hFd.measure_ne_zero (NeZero.ne _))
    hbd.measure_lt_top.ne).ne') (ne_of_gt ?_)
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall hnn)
    ((hcont.continuousOn.integrableOn_compact hbd.isCompact_closure).mono_set subset_closure), pos_iff_ne_zero]
  intro h0
  have h1 : volume (Function.support f) = 0 := hFd.measure_zero_of_invariant _ (fun g => by
    ext z
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, Function.mem_support, Function.mem_support, AddSubgroup.vadd_def,
      vadd_eq_add, add_comm, hper _ (-g).2]) h0
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hne
  exact (hcont.isOpen_support.measure_pos volume
    ⟨z, mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.2 hz)) (Real.exp_pos _).ne'⟩).ne' h1
end GlobalTheory.UnitaryTheta
