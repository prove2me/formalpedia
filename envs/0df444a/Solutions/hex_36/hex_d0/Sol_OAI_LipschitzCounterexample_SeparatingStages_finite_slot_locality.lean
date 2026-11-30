-- Prove2me | solution 1 for OAI.LipschitzCounterexample.SeparatingStages.finite_slot_locality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T21:18:51.379502+00:00
-- url     : https://prove2.me/submissions/92f35533-104b-4db2-90ae-8145fc250377

-- Generated from openai/math@1581d4c lean/OAI/Analysis/LipschitzEquivalence/LocalOrthogonality.lean:L170-L208
-- (upload_full_project.md Phase 4): solution for node OAI.LipschitzCounterexample.SeparatingStages.finite_slot_locality. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_35.hex_5d.Def_LipschitzEquivalence
import Definitions.hex_13.hex_4b.Def_OAI_Analysis_LipschitzEquivalence_FreeSpace
import Definitions.hex_fa.hex_a4.Def_OAI_Analysis_LipschitzEquivalence_NullSequences
import Definitions.hex_00.hex_9e.Def_OAI_Analysis_LipschitzEquivalence_WeightedGraph
import Definitions.hex_b6.hex_47.Def_OAI_Analysis_LipschitzEquivalence_Schur
import Definitions.hex_99.hex_da.Def_OAI_Analysis_LipschitzEquivalence_WeakSums
import Definitions.hex_9f.hex_3e.Def_OAI_Analysis_LipschitzEquivalence_GraphObstruction
import Definitions.hex_0b.hex_9c.Def_OAI_Analysis_LipschitzEquivalence_Localization
import Definitions.hex_ab.hex_21.Def_OAI_Analysis_LipschitzEquivalence_GraphEquivalence
import Definitions.hex_76.hex_2b.Def_OAI_Analysis_LipschitzEquivalence_HilbertDecomposition
import Definitions.hex_6b.hex_6a.Def_OAI_Analysis_LipschitzEquivalence_InverseTails
import Definitions.hex_29.hex_3b.Def_OAI_Analysis_LipschitzEquivalence_SlotRadii
import Definitions.hex_d5.hex_c0.Def_OAI_Analysis_LipschitzEquivalence_GraphEmbedding
import Definitions.hex_19.hex_dc.Def_OAI_Analysis_LipschitzEquivalence_RadialBudget
import Definitions.hex_f5.hex_cb.Def_OAI_Analysis_LipschitzEquivalence_SlotBudget
import Definitions.hex_3a.hex_37.Def_OAI_Analysis_LipschitzEquivalence_BanachAssembly
import Definitions.hex_24.hex_05.Def_OAI_Analysis_LipschitzEquivalence_GlobalInverse
import Definitions.hex_d4.hex_40.Def_OAI_Analysis_LipschitzEquivalence_MovingSlots
import Definitions.hex_9d.hex_ae.Def_OAI_Analysis_LipschitzEquivalence_FiniteApproximants
import Definitions.hex_cb.hex_84.Def_OAI_Analysis_LipschitzEquivalence_SeparatingCoordinates
import Definitions.hex_fc.hex_18.Def_OAI_Analysis_LipschitzEquivalence_SlowAngles
import Definitions.hex_2f.hex_23.Def_OAI_Analysis_LipschitzEquivalence_RotatingStages
import Definitions.hex_a1.hex_b6.Def_OAI_Analysis_LipschitzEquivalence_HilbertBijection
import Definitions.hex_1c.hex_3d.Def_OAI_Analysis_LipschitzEquivalence_LocalOrthogonality
import Theorems.hex_b4.hex_39.Thm_OAI_LipschitzCounterexample_SeparatingStages_pair_slot_locality

-- ---- from OAI.Analysis.LipschitzEquivalence.LocalOrthogonality ----
-- Lean 4.33.1 equivalents of the upstream Lean 4.34 theorem names.
namespace OAI

universe uI

noncomputable section
open scoped BigOperators InnerProductSpace Topology ENNReal
open scoped Topology ENNReal NNReal

namespace LipschitzCounterexample.SeparatingStages
open scoped ENNReal NNReal InnerProductSpace Topology
open HilbertSlots RadialBudget SlowAngles RotatingStages Filter Set

end LipschitzCounterexample.SeparatingStages

namespace LipschitzCounterexample.SeparatingStages
open scoped ENNReal NNReal InnerProductSpace Topology
open HilbertSlots RadialBudget SlowAngles RotatingStages Filter Set

end LipschitzCounterexample.SeparatingStages

namespace LipschitzCounterexample.SeparatingStages
open scoped ENNReal NNReal InnerProductSpace Topology
open HilbertSlots RadialBudget SlowAngles RotatingStages Filter Set

theorem finite_slot_locality {I : Type uI} [Fintype I] (x : I → M) (hx : Function.Injective x) :
    ∃ r : ℝ, 0 < r ∧ ∃ l : ℕ, ∀ i j : I, i ≠ j → ∀ n ≥ l,
      ∀ s ∈ Metric.ball (x i) r, ∀ t ∈ Metric.ball (x j) r,
      ∀ a : BlockLabel n, slot n s a = 0 ∨ slot n t a = 0 := by
  classical
  cases isEmpty_or_nonempty I with
  | inl h =>
    let := h
    exact ⟨1,by norm_num,0,fun i => isEmptyElim i⟩
  | inr h =>
    let := h
    have hp : ∀ i j : I, ∃ r : ℝ, 0 < r ∧ ∃ l : ℕ, i ≠ j → ∀ n ≥ l,
        ∀ s ∈ Metric.ball (x i) r, ∀ t ∈ Metric.ball (x j) r,
        ∀ a : BlockLabel n, slot n s a = 0 ∨ slot n t a = 0 := by
      intro i j
      by_cases hij : i = j
      · exact ⟨1,by norm_num,0,fun hn => (hn hij).elim⟩
      · obtain ⟨r,hr,l,hl⟩ := pair_slot_locality (show x i ≠ x j from fun he => hij (hx he))
        exact ⟨r,hr,l,fun _ => hl⟩
    choose r hr l hl using hp
    let R := Finset.univ.inf' Finset.univ_nonempty (fun i =>
      Finset.univ.inf' Finset.univ_nonempty (r i))
    let L := Finset.univ.sup (fun i => Finset.univ.sup (l i))
    have hR : 0 < R := by
      apply (Finset.lt_inf'_iff Finset.univ_nonempty).mpr
      intro i hi
      exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun j hj => hr i j)
    have hRle : ∀ i j, R ≤ r i j := by
      intro i j
      exact (Finset.inf'_le _ (Finset.mem_univ i)).trans
        (Finset.inf'_le _ (Finset.mem_univ j))
    have hL : ∀ i j, l i j ≤ L := by
      intro i j
      exact (Finset.le_sup (f := l i) (Finset.mem_univ j)).trans
        (Finset.le_sup (f := fun i => Finset.univ.sup (l i)) (Finset.mem_univ i))
    refine ⟨R,hR,L,?_⟩
    intro i j hij n hn s hs t ht a
    exact hl i j hij n ((hL i j).trans hn) s
      (Metric.ball_subset_ball (hRle i j) hs) t (Metric.ball_subset_ball (hRle i j) ht) a

end LipschitzCounterexample.SeparatingStages

end

end OAI

-- ---- platform node ----
open OAI OAI.LipschitzCounterexample OAI.LipschitzCounterexample.SeparatingStages
open scoped BigOperators InnerProductSpace Topology ENNReal
open scoped Topology ENNReal NNReal
open scoped ENNReal NNReal InnerProductSpace Topology
open HilbertSlots RadialBudget SlowAngles RotatingStages Filter Set


theorem solution.{uI} : type_of% @_root_.OAI.LipschitzCounterexample.SeparatingStages.finite_slot_locality.{uI} := @_root_.OAI.LipschitzCounterexample.SeparatingStages.finite_slot_locality.{uI}
