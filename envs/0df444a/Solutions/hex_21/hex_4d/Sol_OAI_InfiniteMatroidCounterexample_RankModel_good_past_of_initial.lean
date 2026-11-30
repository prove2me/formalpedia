-- Prove2me | solution 1 for OAI.InfiniteMatroidCounterexample.RankModel.good_past_of_initial
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-15T03:55:02.361862+00:00
-- url     : https://prove2.me/submissions/c8bedf56-a242-4e4b-9384-f0fbd1857536

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/InfiniteMatroid/TransfiniteConstruction.lean:L66-L81
-- (upload_full_project.md Phase 4): solution for node OAI.InfiniteMatroidCounterexample.RankModel.good_past_of_initial. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_dc.hex_30.Def_InfiniteMatroid
import Definitions.hex_cf.hex_ae.Def_OAI_Combinatorics_InfiniteMatroid_Cardinality
import Definitions.hex_a9.hex_b4.Def_OAI_Combinatorics_InfiniteMatroid_Ideals
import Definitions.hex_09.hex_2f.Def_OAI_Combinatorics_InfiniteMatroid_OrdinalRank
import Definitions.hex_60.hex_ea.Def_OAI_Combinatorics_InfiniteMatroid_FiniteCounting
import Definitions.hex_8e.hex_ad.Def_OAI_Combinatorics_InfiniteMatroid_Basic
import Definitions.hex_83.hex_b7.Def_OAI_Combinatorics_InfiniteMatroid_BlockDensity
import Definitions.hex_35.hex_3d.Def_OAI_Combinatorics_InfiniteMatroid_Columns
import Definitions.hex_58.hex_e0.Def_OAI_Combinatorics_InfiniteMatroid_Cesaro
import Definitions.hex_0b.hex_4a.Def_OAI_Combinatorics_InfiniteMatroid_ProbeLimits
import Definitions.hex_db.hex_8d.Def_OAI_Combinatorics_InfiniteMatroid_SparsePerturbation
import Definitions.hex_8f.hex_61.Def_OAI_Combinatorics_InfiniteMatroid_Interpolation
import Definitions.hex_43.hex_91.Def_OAI_Combinatorics_InfiniteMatroid_LocalBases
import Definitions.hex_17.hex_73.Def_OAI_Combinatorics_InfiniteMatroid_DensityIdeal
import Definitions.hex_24.hex_4d.Def_OAI_Combinatorics_InfiniteMatroid_Reservations
import Definitions.hex_f5.hex_c9.Def_OAI_Combinatorics_InfiniteMatroid_BasisExtension
import Definitions.hex_a3.hex_b9.Def_OAI_Combinatorics_InfiniteMatroid_Zones
import Definitions.hex_8b.hex_6e.Def_OAI_Combinatorics_InfiniteMatroid_Separation
import Definitions.hex_f1.hex_d1.Def_OAI_Combinatorics_InfiniteMatroid_Prototype
import Definitions.hex_94.hex_4f.Def_OAI_Combinatorics_InfiniteMatroid_PrototypeExtension
import Definitions.hex_8a.hex_6c.Def_OAI_Combinatorics_InfiniteMatroid_Matroid
import Definitions.hex_44.hex_05.Def_OAI_Combinatorics_InfiniteMatroid_TransfiniteConstruction

-- ---- from OAI.Combinatorics.InfiniteMatroid.TransfiniteConstruction ----
-- Lean 4.33.1 equivalents of the upstream Lean 4.34 theorem names.
namespace OAI

section
open Set Filter
open scoped Topology symmDiff
namespace InfiniteMatroidCounterexample

lemma stage_subset_past {f : CIndex → Option (Set E0)} {a b : CIndex} (h : b < a) :
    stagePrototypes (f b) ⊆ pastPrototypes f a := by
  intro p hp
  exact mem_iUnion.mpr ⟨⟨b,h⟩,hp⟩
lemma stage_subset_initial {f : CIndex → Option (Set E0)} {a b : CIndex} (h : b ≤ a) :
    stagePrototypes (f b) ⊆ initialPrototypes f a := by
  rcases h.lt_or_eq with h|rfl
  · exact (stage_subset_past h).trans subset_union_left
  · exact subset_union_right
lemma initial_subset_past {f : CIndex → Option (Set E0)} {a b : CIndex} (h : b < a) :
    initialPrototypes f b ⊆ pastPrototypes f a := by
  rintro p (hp|hp)
  · obtain ⟨c,hc⟩ := mem_iUnion.mp hp
    exact stage_subset_past (c.2.trans h) hc
  · exact stage_subset_past h hp
namespace RankModel
variable (R : RankModel D)

lemma good_past_of_initial (f : CIndex → Option (Set E0)) (a : CIndex)
    (h : ∀ b < a, R.GoodPrototypes (initialPrototypes f b)) :
    R.GoodPrototypes (pastPrototypes f a) := by
  constructor
  · intro p hp
    obtain ⟨b,hb⟩ := mem_iUnion.mp hp
    exact (h b b.2).admissible p (Or.inr hb)
  · intro p hp
    obtain ⟨b,hb⟩ := mem_iUnion.mp hp
    exact initial_subset_past b.2 ((h b b.2).flip_closed p (Or.inr hb))
  · intro p hp q hq hne
    obtain ⟨b,hb⟩ := mem_iUnion.mp hp
    obtain ⟨c,hc⟩ := mem_iUnion.mp hq
    have hg := h (max b.1 c.1) (max_lt b.2 c.2)
    exact hg.separated p (stage_subset_initial (le_max_left _ _) hb)
      q (stage_subset_initial (le_max_right _ _) hc) hne

variable (hK : R.ideal = KIdeal)
include hK
end RankModel
end InfiniteMatroidCounterexample
end

end OAI

-- ---- platform node ----
open OAI OAI.InfiniteMatroidCounterexample OAI.InfiniteMatroidCounterexample.RankModel
open Set Filter
open scoped Topology symmDiff


theorem solution : type_of% @_root_.OAI.InfiniteMatroidCounterexample.RankModel.good_past_of_initial := @_root_.OAI.InfiniteMatroidCounterexample.RankModel.good_past_of_initial
