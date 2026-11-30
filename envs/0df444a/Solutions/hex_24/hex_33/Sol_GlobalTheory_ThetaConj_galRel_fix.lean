-- Prove2me | solution 1 for GlobalTheory.ThetaConj.galRel_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:16:54.102516+00:00
-- url     : https://prove2.me/submissions/4fd923f9-6889-4105-a12d-5075bbf675ca

import Mathlib
import Definitions.hex_7d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutesStatement
import Definitions.hex_92.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisConjTorsionTranslatesOddThetaProductStatement
import Definitions.hex_fa.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaComplexConjugationCompatibleStatement
import Definitions.hex_9c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTaylorCoeffAlgebraicAndConjugateStatement
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_6d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPointsStatement
import Definitions.hex_4e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisTaylorSeriesCanonicalOddThetaAllStatement
import Definitions.hex_eb.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicDataStatement
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatumStatement
import Definitions.hex_a6.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniquenessStatement
import Definitions.hex_fd.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorCoeffConjugateSeriesStatement
import Definitions.hex_f6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationIntertwinerUnitaryStatement
import Definitions.hex_f1.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordsAlongOrthonormalRealSubfieldBasisStatement
import Definitions.hex_85.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthoProductThetaMemThetaSpaceOfLatticeStatement
import Definitions.hex_d5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HalfPeriodThetaDifferentiableAndSignedTranslateIStatement
import Definitions.hex_25.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSumTaylorCoordinateSpaceEntireStatement
import Definitions.hex_27.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjProdCompLinearFormsOfCoeffConjStatement
import Definitions.hex_f9.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlgClosureEmbeddingExtendingOnAlgebraicStatement
import Definitions.hex_30.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHomLatticeCommensurableOrthonormalStatement
import Definitions.hex_69.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaIntertwinerPairEqSumCorrespondingRepresentaStatement
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistedTranslateClassInvariantOfMemThetaSpaceStatement
import Definitions.hex_29.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateLatticeEqClosureIndependentPairStatement
import Definitions.hex_28.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionTranslateMemThetaPullbackSpanStatement
import Definitions.hex_d6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormalisedThetaPullbackMemTorsionTranslatesSpanAStatement
import Definitions.hex_33.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionMapCarriesTorusLatticesStatement
import Definitions.hex_df.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionTranslatesSpanTaylorCoeffsAlgebraicStatement
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_PderivIterEqPderivListOfDifferentiableOn
import Definitions.hex_b2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTraceCompatibleTorusEmbeddingStandardTorus
import Definitions.hex_d4.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaVacuaConjugatesCmPoints
import Theorems.hex_3f.hex_4e.Thm_GlobalTheory_ThetaConj_nsmul_mem_LaB
import Theorems.hex_6b.hex_65.Thm_GlobalTheory_ThetaConj_tr_comb
import Theorems.hex_aa.hex_25.Thm_GlobalTheory_ThetaConj_al_eq
import Theorems.hex_cf.hex_c7.Thm_GlobalTheory_ThetaConj_al_eq_wdPh
import Theorems.hex_84.hex_27.Thm_GlobalTheory_ThetaConj_dataIn
import Theorems.hex_c5.hex_af.Thm_GlobalTheory_ThetaConj_step
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_a7.hex_05.Thm_GlobalTheory_ConjPoint_IsConj_mul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_fc.hex_da.Thm_GlobalTheory_JetConj_JetRel_mul
import Theorems.hex_fd.hex_a9.Thm_GlobalTheory_T_admJ_and_torsion_data_algebraic
import Theorems.hex_ae.hex_15.Thm_GlobalTheory_T_galStar_complexMultiplication_points
import Theorems.hex_5c.hex_3c.Thm_GlobalTheory_T_idealPeriodLattice_of_curveDatum
import Theorems.hex_1a.hex_90.Thm_GlobalTheory_T_inducedType_thetaGenusOne_permutes
import Theorems.hex_fc.hex_38.Thm_GlobalTheory_T_theta_space_selfDual_pair_at_most_line
import Theorems.hex_62.hex_96.Thm_GlobalTheory_T_torsionMap_carries_torus_lattices
import Theorems.hex_18.hex_3c.Thm_GlobalTheory_ThetaConj_CjF_mul
import Theorems.hex_89.hex_d2.Thm_GlobalTheory_ThetaConj_Comm_mul
import Theorems.hex_4d.hex_ce.Thm_GlobalTheory_ThetaConj_cj_neg_one
import Theorems.hex_04.hex_9d.Thm_GlobalTheory_ThetaConj_cj_one
import Theorems.hex_c2.hex_35.Thm_GlobalTheory_ThetaConj_isTraceCompatibleTorusEmbedding_standardTorus
import Theorems.hex_bc.hex_a3.Thm_GlobalTheory_WeilPairingGalois_cj_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.ThetaConj
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaConj
variable {D : D7} {N N' r : ℕ}
variable {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (hc : Crv D cc δ) {ρ : Qbar →ₐ[ℚ] ℂ}
  {b : Fin r → Matrix (Fin N') (Fin N) D.host.E} (hb : OnB D b)
include hc
include hb
namespace GlobalTheory.ThetaConj
theorem _root_.solution (hK : FixK D Qbar ρ) {F F' : VC D N N' → ℂ} (hF : F ∈ Tr D (tor0 D cc δ) b)
    (hFF : CjF D Qbar ρ F F') {k : ℕ} (hk : 0 < k) :
    GalRel D (tor0 D cc δ) (torConj D (tor0 D cc δ) Qbar ρ) Qbar ρ b k F F' := by
  have hG := (GlobalTheory.T.inducedType_thetaGenusOne_permutes D).1
  obtain ⟨s, c, t, m, hm, ht, he⟩ := tr_comb hF
  have hmk : 0 < m * k := Nat.mul_pos hm hk
  obtain ⟨h1, -, h2⟩ := GlobalTheory.T.torsionMap_carries_torus_lattices D hG (GlobalTheory.T.galStar_complexMultiplication_points D) cc δ hc Qbar ρ hK (dataIn hc)
      ((GlobalTheory.T.admJ_and_torsion_data_algebraic D hG).2 cc δ hc).2 N N' r b hb (2 * (m * k)) (by omega)
  refine ⟨AdpB D (tor0 D cc δ) Qbar ρ b (2 * (m * k)), h1, fun Y hY hKL => ?_⟩
  obtain ⟨h3, h4, h5⟩ := h2 k Y hk ⟨2 * m, by ring⟩ hY
  refine ⟨h3, h4, h5, fun x x' hR hx => ?_⟩
  have hx1 : (m * k) • x ∈ LaB D (tor0 D cc δ) b :=
    nsmul_mem_LaB (isTraceCompatibleTorusEmbedding_standardTorus D hG cc δ) (GlobalTheory.T.idealPeriodLattice_of_curveDatum D hG cc δ hc).2.2.2.2 (hY.mul m) hx
  obtain ⟨h6, h7⟩ := step hc hb hK hF hmk (fun i => by
    rw [mul_nsmul]; exact AddSubgroup.nsmul_mem _ (ht i) k) he hFF hx1 hR
  obtain ⟨q, hq⟩ := (GlobalTheory.T.theta_space_selfDual_pair_at_most_line D hG cc δ hc N N' _ hKL).2.2.2.2.2.2 x hx
  obtain ⟨e1, e2⟩ := al_eq hq
  have hpm : (-1 : ℂ) ^ q = 1 ∨ (-1 : ℂ) ^ q = -1 := by
    rcases Int.even_or_odd q with h | h
    · exact Or.inl h.neg_one_zpow
    · exact Or.inr h.neg_one_zpow
  have hmem : (-1 : ℂ) ^ q ∈ Qbar := zpow_mem (neg_mem (one_mem _)) q
  have h8 := h7 (e2 ▸ hmem)
  rw [e2] at h8
  have h9 : al D (torConj D (tor0 D cc δ) Qbar ρ) x' = cj Qbar ρ ((-1 : ℂ) ^ q) := by
    rw [al_eq_wdPh, h8]
    rw [← h8]
    rcases hpm with h | h
    · rw [h, cj_one]; norm_num
    · rw [h, cj_neg_one]; norm_num
  unfold aU
  rw [h9, e1]
  exact h6.mul hmem
end GlobalTheory.ThetaConj
