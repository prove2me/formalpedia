-- Prove2me | solution 1 for OAI.TreeEdit.BinaryLower.Code.block_pair_bad_count_le
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T18:44:05.620416+00:00
-- url     : https://prove2.me/submissions/7af98213-5b29-48ca-bcfd-843a3b74b068

import Mathlib
import Definitions.hex_ef.hex_07.Def_BinaryEditLower
import Definitions.hex_50.hex_ad.Def_OAI_Combinatorics_TreeEdit_Model__BinaryEditLower
import Definitions.hex_49.hex_05.Def_OAI_Combinatorics_BinaryEdit_Model
import Definitions.hex_d7.hex_55.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeWords
import Definitions.hex_8b.hex_a4.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeGeometry
import Definitions.hex_ec.hex_e8.Def_OAI_Combinatorics_BinaryEdit_FiniteVectors
import Definitions.hex_a1.hex_d9.Def_OAI_Combinatorics_BinaryEdit_FiniteVectorRestrictions
import Definitions.hex_f5.hex_fe.Def_OAI_Combinatorics_BinaryEdit_WordFinite
import Definitions.hex_78.hex_e7.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeInstantiation
import Definitions.hex_93.hex_15.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeTags
import Definitions.hex_46.hex_87.Def_OAI_Combinatorics_BinaryEdit_TaggedGaps
import Definitions.hex_3d.hex_90.Def_OAI_Combinatorics_BinaryEdit_TaggedNonsplit
import Definitions.hex_1f.hex_7f.Def_OAI_Combinatorics_TreeEdit_EditMetric__BinaryEditLower
import Definitions.hex_3f.hex_08.Def_OAI_Combinatorics_TreeEdit_Alignments__BinaryEditLower
import Definitions.hex_45.hex_6d.Def_OAI_Combinatorics_BinaryEdit_LCS
import Definitions.hex_72.hex_6c.Def_OAI_Combinatorics_BinaryEdit_TaggedExtraction
import Definitions.hex_b4.hex_5f.Def_OAI_Combinatorics_BinaryEdit_BlockExtraction
import Definitions.hex_40.hex_0f.Def_OAI_Combinatorics_BinaryEdit_TaggedRowLCS
import Definitions.hex_83.hex_7a.Def_OAI_Combinatorics_BinaryEdit_FiniteSeparation
import Definitions.hex_a2.hex_d7.Def_OAI_Combinatorics_BinaryEdit_Branching
import Definitions.hex_86.hex_e0.Def_OAI_Combinatorics_BinaryEdit_FiniteActivityBridge
import Definitions.hex_a7.hex_fc.Def_OAI_Combinatorics_BinaryEdit_FiniteFourier
import Definitions.hex_b8.hex_ac.Def_OAI_Combinatorics_BinaryEdit_ScalarCutsBool
import Definitions.hex_73.hex_b2.Def_OAI_Combinatorics_BinaryEdit_FiniteCoordinates
import Definitions.hex_bd.hex_e2.Def_OAI_Combinatorics_BinaryEdit_FiniteWordDetection
import Definitions.hex_99.hex_0f.Def_OAI_Combinatorics_BinaryEdit_CheapTranslations
import Definitions.hex_50.hex_79.Def_OAI_Combinatorics_BinaryEdit_Distortion
import Definitions.hex_5e.hex_5a.Def_OAI_Combinatorics_BinaryEdit_EditMetric
import Definitions.hex_a1.hex_63.Def_OAI_Combinatorics_BinaryEdit_ParameterImage
import Definitions.hex_d4.hex_a1.Def_OAI_Combinatorics_BinaryEdit_FiniteParameters
import Definitions.hex_8a.hex_ca.Def_OAI_Combinatorics_BinaryEdit_EncodedImage
import Definitions.hex_0c.hex_43.Def_OAI_Combinatorics_BinaryEdit_FiniteFamilyTransfer
import Definitions.hex_cf.hex_ab.Def_OAI_Combinatorics_BinaryEdit_CodeNumerics
import Definitions.hex_d3.hex_62.Def_OAI_Combinatorics_BinaryEdit_RandomMatching
import Definitions.hex_f0.hex_d4.Def_OAI_Combinatorics_BinaryEdit_SegmentMatchingCount
import Definitions.hex_98.hex_45.Def_OAI_Combinatorics_BinaryEdit_CodeUnionBound
import Definitions.hex_0b.hex_9b.Def_OAI_Combinatorics_BinaryEdit_SegmentCode
import Definitions.hex_82.hex_c3.Def_OAI_Combinatorics_BinaryEdit_CodeAdditive
import Definitions.hex_54.hex_91.Def_OAI_Combinatorics_BinaryEdit_MatchingSpanBudget
import Theorems.hex_61.hex_62.Thm_OAI_TreeEdit_BinaryLower_matchingSpan_gap_budget
import Theorems.hex_47.hex_61.Thm_OAI_TreeEdit_BinaryLower_card_grid_chain_le

open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower OAI.TreeEdit.BinaryLower.Code


theorem solution {r M P : ℕ} (hP : 0 < P)
    (f g : Fin r → Fin (M * P)) (hf : StrictMono f) (hg : StrictMono g)
    (bad : ℕ × ℕ → Prop) [DecidablePred bad] (a₀ : ℕ)
    (hlarge : ∀ b ∈ (Finset.univ.image (fun i => ((f i).val / P, (g i).val / P))).filter bad,
      a₀ ≤ (Finset.univ.filter (fun i => ((f i).val / P, (g i).val / P) = b)).card →
      (Finset.univ.filter (fun i => ((f i).val / P, (g i).val / P) = b)).card ≤
        100 * (((matchingSpan f (fun i => ((f i).val / P, (g i).val / P)) b).card -
          (Finset.univ.filter (fun i => ((f i).val / P, (g i).val / P) = b)).card) +
          ((matchingSpan g (fun i => ((f i).val / P, (g i).val / P)) b).card -
          (Finset.univ.filter (fun i => ((f i).val / P, (g i).val / P) = b)).card))) :
    (Finset.univ.filter (fun i => bad ((f i).val / P, (g i).val / P))).card ≤
      200 * (M * P - r) + 2 * M * a₀ := by
  classical
  set L : Fin r → ℕ × ℕ := fun i => ((f i).val / P, (g i).val / P) with hL
  set S := Finset.univ.image L with hS
  set B := S.filter bad with hB
  set c : ℕ × ℕ → ℕ := fun b => (Finset.univ.filter (fun i => L i = b)).card with hc
  have hmonoL : ∀ i j, i ≤ j → (L i).1 ≤ (L j).1 ∧ (L i).2 ≤ (L j).2 := fun i j hij =>
    ⟨Nat.div_le_div_right (hf.monotone hij), Nat.div_le_div_right (hg.monotone hij)⟩
  have hconv : ∀ {i j k : Fin r}, i ≤ j → j ≤ k → L i = L k → L j = L i := by
    intro i j k hij hjk hik
    have a1 := hmonoL i j hij
    have a2 := hmonoL j k hjk
    rw [hik] at a1
    exact Prod.ext (by have := a1.1; have := a2.1; rw [hik]; omega) (by have := a1.2; have := a2.2; rw [hik]; omega)
  -- bad count as sum over B
  have hsum : (Finset.univ.filter (fun i => bad (L i))).card = ∑ b ∈ B, c b := by
    rw [Finset.card_eq_sum_card_fiberwise (f := L) (t := B)]
    · refine Finset.sum_congr rfl fun b hb => congrArg Finset.card (Finset.ext fun i => ?_)
      have hbad : bad b := (Finset.mem_filter.1 hb).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hbad, h⟩
    · intro i hi
      exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), (Finset.mem_filter.1 hi).2⟩
  -- per-label bound
  have hper : ∀ b ∈ B, c b ≤ a₀ + 100 * (((matchingSpan f L b).card - c b) + ((matchingSpan g L b).card - c b)) := by
    intro b hb
    by_cases h : a₀ ≤ c b
    · have := hlarge b hb h
      change c b ≤ 100 * (((matchingSpan f L b).card - c b) + ((matchingSpan g L b).card - c b)) at this
      omega
    · omega
  have hgf := matchingSpan_gap_budget f hf L hconv B
  have hgg := matchingSpan_gap_budget g hg L hconv B
  have hcardS : S.card ≤ M + M - 1 := by
    apply card_grid_chain_le
    · intro p hp
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
      constructor
      · exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (f i).isLt (Nat.mul_comm M P))
      · exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (g i).isLt (Nat.mul_comm M P))
    · intro p hp q hq
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      rcases le_total i j with h | h
      · exact Or.inl (hmonoL i j h)
      · exact Or.inr (hmonoL j i h)
  have hBS : B.card ≤ S.card := Finset.card_filter_le _ _
  change (Finset.univ.filter (fun i => bad (L i))).card ≤ _
  rw [hsum]
  calc ∑ b ∈ B, c b ≤ ∑ b ∈ B, (a₀ + 100 * (((matchingSpan f L b).card - c b) + ((matchingSpan g L b).card - c b))) :=
        Finset.sum_le_sum hper
    _ = B.card * a₀ + 100 * (∑ b ∈ B, ((matchingSpan f L b).card - c b) +
          ∑ b ∈ B, ((matchingSpan g L b).card - c b)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (2 * M) * a₀ + 100 * ((M * P - r) + (M * P - r)) := by
        gcongr
        all_goals first | omega | exact hgf | exact hgg
    _ = 200 * (M * P - r) + 2 * M * a₀ := by ring

