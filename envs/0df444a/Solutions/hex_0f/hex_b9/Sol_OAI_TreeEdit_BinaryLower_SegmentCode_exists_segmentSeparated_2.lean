-- Prove2me | solution 2 for OAI.TreeEdit.BinaryLower.SegmentCode.exists_segmentSeparated
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T21:04:34.718793+00:00
-- url     : https://prove2.me/submissions/77435770-de57-4fd1-8946-7a1c4a848871

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/BinaryEdit/SegmentCode.lean:L80-L106
-- (upload_full_project.md Phase 4): solution for node OAI.TreeEdit.BinaryLower.SegmentCode.exists_segmentSeparated. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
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
import Theorems.hex_d7.hex_6d.Thm_OAI_TreeEdit_BinaryLower_CodeUnionBound_exists_avoiding_of_sum_card_lt
import Theorems.hex_9b.hex_15.Thm_OAI_TreeEdit_BinaryLower_SegmentCode_comparisonBad_fraction_le

-- ---- from OAI.Combinatorics.BinaryEdit.CodeUnionBound ----
namespace OAI

/-!
Finite union-bound lemmas for the independent random binary codebook argument
in polynomial-code.tex, Lemma `lem:random-segments`.
-/

namespace TreeEdit.BinaryLower
namespace CodeUnionBound

open scoped BigOperators

/-- The same existence statement in terms of real-valued probability bounds
for the uniform distribution on a nonempty finite ambient type. -/
theorem exists_avoiding_of_probability_bounds
    {Ω I : Type*} [Fintype Ω] [Nonempty Ω] [Fintype I]
    (bad : I → Finset Ω) (p : I → ℝ)
    (hbound : ∀ i, ((bad i).card : ℝ) / Fintype.card Ω ≤ p i)
    (hsum : (∑ i, p i) < 1) :
    ∃ ω : Ω, ∀ i : I, ω ∉ bad i := by
  apply exists_avoiding_of_sum_card_lt bad
  have hpos : (0 : ℝ) < Fintype.card Ω := by
    exact_mod_cast Fintype.card_pos
  have hsum' : (∑ i, ((bad i).card : ℝ)) / Fintype.card Ω < 1 := by
    rw [Finset.sum_div]
    exact (Finset.sum_le_sum fun i _ => hbound i).trans_lt hsum
  have hc : (∑ i, ((bad i).card : ℝ)) < Fintype.card Ω := by
    simpa using (div_lt_iff₀ hpos).mp hsum'
  exact_mod_cast hc

/-- A uniform bad-event estimate needs only a bound on the number of events. -/
theorem exists_avoiding_of_uniform_probability_bound
    {Ω I : Type*} [Fintype Ω] [Nonempty Ω] [Fintype I]
    (bad : I → Finset Ω) (ε : ℝ)
    (hbound : ∀ i, ((bad i).card : ℝ) / Fintype.card Ω ≤ ε)
    (hsum : (Fintype.card I : ℝ) * ε < 1) :
    ∃ ω : Ω, ∀ i : I, ω ∉ bad i := by
  apply exists_avoiding_of_probability_bounds bad (fun _ => ε) hbound
  simpa using hsum

theorem card_segmentComparison (K P : ℕ) :
    Fintype.card (SegmentComparison K P) = K ^ 2 * P ^ 3 := by
  simp only [SegmentComparison, Fintype.card_prod, Fintype.card_fin]
  ring

end CodeUnionBound
end TreeEdit.BinaryLower

end OAI

-- ---- from OAI.Combinatorics.BinaryEdit.SegmentCode ----
-- Lean 4.33.1 equivalents of the upstream Lean 4.34 theorem names.
private theorem dite_eq_left.{u} {c : Prop} {h : Decidable c} (hc : c) {α : Sort u} {t : c → α} {e : ¬c → α} : (dite c t e) = t hc := @dif_pos c h hc α t e

namespace OAI

/-!
Finite probabilistic construction of a codebook simultaneously separating every
long segment of every pair of differently labelled blocks. Counting is done on
all Boolean codebooks, so no randomness or existence hypothesis is retained.
-/

namespace TreeEdit.BinaryLower.SegmentCode

open RandomMatching CodeUnionBound

/-- A finite numerical union-bound criterion produces one codebook that works
for every pair of labels, every valid pair of windows, and every matching. -/
theorem exists_segmentSeparated (K P a₀ : ℕ)
    (hprob : (K : ℝ)^2 * ((P+1 : ℕ) : ℝ)^3 * (9/10 : ℝ)^a₀ < 1) :
    ∃ c : Fin K → Fin P → Bool, SegmentSeparated c a₀ := by
  classical
  have hsum : (Fintype.card (SegmentComparison K (P+1)) : ℝ) *
      (9/10 : ℝ)^a₀ < 1 := by
    simpa only [card_segmentComparison, Nat.cast_mul, Nat.cast_pow] using hprob
  obtain ⟨c, hc⟩ := exists_avoiding_of_uniform_probability_bound
    (comparisonBad (K := K) (P := P) a₀) ((9/10 : ℝ)^a₀)
    (comparisonBad_fraction_le a₀) hsum
  refine ⟨c, ?_⟩
  intro k l hkl a i j ha hi hj r f g heq
  by_contra hn
  have hs : a-a/100 ≤ r := by omega
  let fs : IncreasingPositions a (a-a/100) :=
    ⟨fun t => f.1 (Fin.castLE hs t), f.2.comp (Fin.strictMono_castLE hs)⟩
  let gs : IncreasingPositions a (a-a/100) :=
    ⟨fun t => g.1 (Fin.castLE hs t), g.2.comp (Fin.strictMono_castLE hs)⟩
  let t : SegmentComparison K (P+1) :=
    (k, l, ⟨a, by omega⟩, ⟨i, by omega⟩, ⟨j, by omega⟩)
  apply hc t
  dsimp [t, comparisonBad]
  rw [dite_eq_left ⟨hkl, ha, hi, hj⟩]
  simp only [segmentMatchingEvent, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fs, gs, fun u => heq (Fin.castLE hs u)⟩

end TreeEdit.BinaryLower.SegmentCode

end OAI

-- ---- platform node ----
open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower OAI.TreeEdit.BinaryLower.SegmentCode
open RandomMatching CodeUnionBound


theorem solution : type_of% @_root_.OAI.TreeEdit.BinaryLower.SegmentCode.exists_segmentSeparated := @_root_.OAI.TreeEdit.BinaryLower.SegmentCode.exists_segmentSeparated
