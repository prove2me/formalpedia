-- Prove2me | solution 1 for GlobalTheory.RestDegree.rest_degree_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:50:50.034139+00:00
-- url     : https://prove2.me/submissions/90678eba-998e-4c9c-8f0d-79bc11ecbabe

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_KappaRowsEntriesLeSizes
import Definitions.hex_54.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RealPlaceLabelBijectiveCardEqF
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
import Definitions.hex_24.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightRestDegreeAfterGapsBounds
import Theorems.hex_08.hex_db.Thm_GlobalTheory_RestDegree_restAt_bounds
import Theorems.hex_a7.hex_67.Thm_GlobalTheory_RestDegree_sizes_le
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_58.hex_bc.Thm_Formalism_L2_Pj_partitionExtendByZero_antitone
import Theorems.hex_bf.hex_78.Thm_GlobalTheory_RunDepth_plOf_bijective_card
import Theorems.hex_e7.hex_bb.Thm_GlobalTheory_WeightExponents_weight_exponents


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.FormalSeriesBounds GlobalTheory.GoodDepth GlobalTheory.RunDepth
noncomputable section
open GlobalTheory GlobalTheory.RestDegree
namespace GlobalTheory.RestDegree
theorem _root_.solution : ∀ (D : D7) (L : SizeData₂ D) (Pm : ParameterChoice' D L) (Tp : ParamsT D L Pm) (hK : DV.KapDef D) (T : Core D), T.Q.Pins → ∀ j : ℕ, InR D j →
  0 ≤ restOf (numOf D L) (T.Q.Dw j) (fun z => DV.tauEmb D (plOf D z)) (wtA (lR Tp hK j)) ∧
  (Tp.TO : ℝ) * restOf (numOf D L) (T.Q.Dw j) (fun z => DV.tauEmb D (plOf D z)) (wtA (lR Tp hK j)) ≤ 100 * (D.R.f * D.R.k * ((numOf D L).Sc + (numOf D L).eta)) := by
  intro D L Pm Tp hK T hp j hj
  obtain ⟨hD, -, -, -, hw⟩ := GlobalTheory.WeightExponents.weight_exponents D T.Q hp j hj (lR Tp hK j)
  obtain ⟨hb, hc⟩ := plOf_bijective_card D
  have key : restOf (numOf D L) (T.Q.Dw j) (fun z => DV.tauEmb D (plOf D z)) (wtA (lR Tp hK j)) =
      ∑ τ, restAt (lR Tp hK j) τ := by
    have e1 : (∑ z : RPl D.R, (gapW (numOf D L) (fun z => DV.tauEmb D (plOf D z)) (wtA (lR Tp hK j)) z : ℝ)) =
        ∑ τ, ((ext0 ((lR Tp hK j).aP τ) (D.R.k - 2) : ℝ) - ext0 ((lR Tp hK j).aP τ) (D.R.k - 1)) := by
      refine Fintype.sum_bijective _ hb _ _ fun z => ?_
      show ((wtA (lR Tp hK j) (DV.tauEmb D (plOf D z), D.R.k - 2) -
        wtA (lR Tp hK j) (DV.tauEmb D (plOf D z), D.R.k - 1) : ℕ) : ℝ) = _
      rw [(hw _ _).1, (hw _ _).1, Nat.cast_sub (partitionExtendByZero_antitone ((lR Tp hK j).aPlus_antitone _) (by omega))]
    unfold restOf restAt
    rw [hD, Finset.sum_sub_distrib, ← Finset.mul_sum, ← e1]
    unfold WeightAlgebra.DF WeightAlgebra.degP
    push_cast
    rfl
  rw [key, Finset.mul_sum]
  refine ⟨Finset.sum_nonneg fun τ _ => (restAt_bounds Tp hK j hj τ).1, ?_⟩
  have h1 := Finset.sum_le_card_nsmul Finset.univ _ _ (fun τ _ => (restAt_bounds Tp hK j hj τ).2)
  rw [Finset.card_univ, hc, nsmul_eq_mul] at h1
  obtain ⟨s1, s2, s3⟩ := sizes_le Tp
  have hk : (0 : ℝ) ≤ D.R.k := Nat.cast_nonneg _
  have he := L.etaSz_pos
  have h2 : L.Sc + 3 * L.etaSz + 12 * D.R.k ≤ 100 * ((numOf D L).Sc + (numOf D L).eta) := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (D.R.f : ℝ) * D.R.k)
  linarith
end GlobalTheory.RestDegree
