-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.pairAt_hasFDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:41:36.162615+00:00
-- url     : https://prove2.me/submissions/5cd444c9-a9bb-42ea-8684-5e61c8546e4c

import Definitions.hex_df.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSELeib
import Definitions.hex_ec.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEPairAtDeriv
import Theorems.hex_22.hex_15.Thm_Formalism_FourierDecayAlt_P_CutSE_slice_hasFDerivAt
import Theorems.hex_bb.hex_e9.Thm_Formalism_FourierDecayAlt_P_CutSE_hsInner_hasFDerivAt
import Theorems.hex_55.hex_73.Thm_P2M_Formalism_FourierDecayAlt_P_CutSE_norm_wl_le__2b778b06d501
import Theorems.hex_1d.hex_48.Thm_Formalism_FourierDecayAlt_P_CutSE_slice_bound
import Theorems.hex_43.hex_af.Thm_Formalism_FourierDecayAlt_P5_HerC_int_lc
import Theorems.hex_35.hex_d5.Thm_Formalism_FourierDecayAlt_P5_HerC_op_lc
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_2c.hex_26.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_add
import Theorems.hex_3c.hex_c9.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_add
import Theorems.hex_e8.hex_6a.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_add
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_a8.hex_67.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_add
import Theorems.hex_8a.hex_08.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_MemM_add
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_cf.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_add
import Theorems.hex_1f.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_add
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_b2.hex_ac.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_add
import Theorems.hex_9d.hex_96.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_add
import Theorems.hex_82.hex_6f.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M1
import Theorems.hex_a8.hex_ad.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M2
import Theorems.hex_03.hex_44.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M3
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_e0.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_add
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_81.hex_78.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_add
import Theorems.hex_60.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_add
import Theorems.hex_43.hex_49.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_add
import Theorems.hex_ff.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_add
import Theorems.hex_37.hex_a1.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_add
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_e0.hex_d0.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_add
import Theorems.hex_c5.hex_7d.Thm_Formalism_FourierDecayAlt_P_TLA_W4_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_8c.hex_13.Thm_Formalism_FourierDecayAlt_P_Ux10_slice_bound
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_8f.hex_c8.Thm_Formalism_FourierDecayAlt_P_WordLiftInduction_bound
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution (X : ActualOps k r z z' π π') (μ : Measure (Mt k r))
    (hμ : B.IsHaarOn (Glev k r (Fin.last r)) μ) (l : Fin r) (Φ Ψ : RadSp k r z z' π π')
    (hΦ : Φ ∈ lcSub k r z z' π π') (hΨ : Ψ ∈ lcSub k r z z' π π') (y : Fin r → ℂ) {t : ℂ} (ht : t ≠ 0)
    (hyO : Function.update y l t ∈ OmX r) :
    HasFDerivAt (fun s => pairAt μ Φ Ψ (Function.update y l s))
      (wl (pairAt μ (dT X l Φ) Ψ (Function.update y l t) + pairAt μ Φ (dTb X l Ψ) (Function.update y l t))
        (pairAt μ (dTb X l Φ) Ψ (Function.update y l t) + pairAt μ Φ (dT X l Ψ) (Function.update y l t))) t := by
  have hTΦ : dT X l Φ ∈ lcSub k r z z' π π' := op_lc X l 2 _ (op_lc X l 0 _ hΦ)
  have hTbΦ : dTb X l Φ ∈ lcSub k r z z' π π' := op_lc X l 5 _ (op_lc X l 3 _ hΦ)
  have hTΨ : dT X l Ψ ∈ lcSub k r z z' π π' := op_lc X l 2 _ (op_lc X l 0 _ hΨ)
  have hTbΨ : dTb X l Ψ ∈ lcSub k r z z' π π' := op_lc X l 5 _ (op_lc X l 3 _ hΨ)
  obtain ⟨δ1, hδ1, C1, hC1, M1, hB1⟩ := slice_bound (dT X l Φ) Ψ hTΦ l y hyO
  obtain ⟨δ2, hδ2, C2, hC2, M2, hB2⟩ := slice_bound Φ (dTb X l Ψ) hΦ l y hyO
  obtain ⟨δ3, hδ3, C3, hC3, M3, hB3⟩ := slice_bound (dTb X l Φ) Ψ hTbΦ l y hyO
  obtain ⟨δ4, hδ4, C4, hC4, M4, hB4⟩ := slice_bound Φ (dT X l Ψ) hΦ l y hyO
  have htn : 0 < ‖t‖ := norm_pos_iff.2 ht
  set δ : ℝ := min (min (min δ1 δ2) (min δ3 δ4)) ‖t‖ with hδdef
  have hδ : 0 < δ := lt_min (lt_min (lt_min hδ1 hδ2) (lt_min hδ3 hδ4)) htn
  have hb : ∀ s ∈ Metric.ball t δ, s ∈ Metric.ball t δ1 ∧ s ∈ Metric.ball t δ2 ∧ s ∈ Metric.ball t δ3 ∧
      s ∈ Metric.ball t δ4 ∧ s ≠ 0 := by
    intro s hs
    have hs' : dist s t < δ := hs
    have e1 : δ ≤ δ1 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have e2 : δ ≤ δ2 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have e3 : δ ≤ δ3 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have e4 : δ ≤ δ4 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have e5 : δ ≤ ‖t‖ := min_le_right _ _
    refine ⟨lt_of_lt_of_le hs' e1, lt_of_lt_of_le hs' e2, lt_of_lt_of_le hs' e3, lt_of_lt_of_le hs' e4, ?_⟩
    rintro rfl
    rw [dist_comm, dist_zero_right] at hs'
    linarith
  have iA : Integrable (fun g : Mt k r =>
      B.hsInner ((dT X l Φ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l t) (Matrix.of g))
          ((Ψ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l t) (Matrix.of g)) +
        B.hsInner ((Φ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l t) (Matrix.of g))
          ((dTb X l Ψ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l t) (Matrix.of g))) μ :=
    (int_lc μ hμ hTΦ hΨ _).add (int_lc μ hμ hΦ hTbΨ _)
  have iB : Integrable (fun g : Mt k r =>
      B.hsInner ((dTb X l Φ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l t) (Matrix.of g))
          ((Ψ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l t) (Matrix.of g)) +
        B.hsInner ((Φ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l t) (Matrix.of g))
          ((dT X l Ψ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l t) (Matrix.of g))) μ :=
    (int_lc μ hμ hTbΦ hΨ _).add (int_lc μ hμ hΦ hTΨ _)
  have iC : ∀ (C : Set (Mt k r)) (M : ℝ), IsCompact C → Integrable (fun g : Mt k r => C.indicator (fun _ => M) g) μ :=
    fun C M hC => (integrable_indicator_iff hC.measurableSet).mpr (integrableOn_const (hμ.finite_compact C hC).ne)
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (𝕜 := ℝ)
    (F := fun s (g : Mt k r) => B.hsInner ((Φ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l s) (Matrix.of g))
      ((Ψ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l s) (Matrix.of g)))
    (F' := fun s (g : Mt k r) => wl
      (B.hsInner ((dT X l Φ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l s) (Matrix.of g))
          ((Ψ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l s) (Matrix.of g)) +
        B.hsInner ((Φ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l s) (Matrix.of g))
          ((dTb X l Ψ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l s) (Matrix.of g)))
      (B.hsInner ((dTb X l Φ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l s) (Matrix.of g))
          ((Ψ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l s) (Matrix.of g)) +
        B.hsInner ((Φ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l s) (Matrix.of g))
          ((dT X l Ψ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l s) (Matrix.of g))))
    (x₀ := t)
    (bound := fun g => (C1.indicator (fun _ => M1) g + C2.indicator (fun _ => M2) g) +
      (C3.indicator (fun _ => M3) g + C4.indicator (fun _ => M4) g))
    (s := Metric.ball t δ) (Metric.ball_mem_nhds t hδ)
    (Filter.Eventually.of_forall fun s => (int_lc μ hμ hΦ hΨ _).aestronglyMeasurable)
    (int_lc μ hμ hΦ hΨ _)
    ((iA.aestronglyMeasurable.smul_const (ContinuousLinearMap.id ℝ ℂ)).add
      (iB.aestronglyMeasurable.smul_const Complex.conjCLE.toContinuousLinearMap))
    (Filter.Eventually.of_forall fun g s hs => by
      obtain ⟨h1, h2, h3, h4, -⟩ := hb s hs
      refine (norm_wl_le' _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (hB1 s h1 g) (hB2 s h2 g)))
        ((norm_add_le _ _).trans (add_le_add (hB3 s h3 g) (hB4 s h4 g)))))
    (((iC C1 M1 hC1).add (iC C2 M2 hC2)).add ((iC C3 M3 hC3).add (iC C4 M4 hC4)))
    (Filter.Eventually.of_forall fun g s hs => by
      obtain ⟨-, -, -, -, hs0⟩ := hb s hs
      exact hsInner_hasFDerivAt (slice_hasFDerivAt X l Φ y (Matrix.of g) hs0)
        (slice_hasFDerivAt X l Ψ y (Matrix.of g) hs0))
  have hint : ∫ g, wl
      (B.hsInner ((dT X l Φ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l t) (Matrix.of g))
          ((Ψ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l t) (Matrix.of g)) +
        B.hsInner ((Φ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l t) (Matrix.of g))
          ((dTb X l Ψ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l t) (Matrix.of g)))
      (B.hsInner ((dTb X l Φ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l t) (Matrix.of g))
          ((Ψ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l t) (Matrix.of g)) +
        B.hsInner ((Φ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l t) (Matrix.of g))
          ((dT X l Ψ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l t) (Matrix.of g))) ∂μ =
      wl (pairAt μ (dT X l Φ) Ψ (Function.update y l t) + pairAt μ Φ (dTb X l Ψ) (Function.update y l t))
        (pairAt μ (dTb X l Φ) Ψ (Function.update y l t) + pairAt μ Φ (dT X l Ψ) (Function.update y l t)) := by
    unfold wl
    rw [integral_add (iA.smul_const _) (iB.smul_const _), integral_smul_const, integral_smul_const,
      integral_add (int_lc μ hμ hTΦ hΨ _) (int_lc μ hμ hΦ hTbΨ _),
      integral_add (int_lc μ hμ hTbΦ hΨ _) (int_lc μ hμ hΦ hTΨ _)]
    rfl
  rw [hint] at key
  exact key
end Formalism.FourierDecayAlt.P.CutSE
