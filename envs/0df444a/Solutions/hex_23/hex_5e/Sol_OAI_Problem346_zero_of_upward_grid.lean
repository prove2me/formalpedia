-- Prove2me | solution 1 for OAI.Problem346.zero_of_upward_grid
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-15T18:13:37.89123+00:00
-- url     : https://prove2.me/submissions/94a4cdfb-e2c6-46f1-ac76-4d8e8eee9eb7

-- Generated from openai/math@1581d4c lean/OAI/RepresentationTheory/FoulkesHowe/GridCancellation.lean:L9-L52
-- (upload_full_project.md Phase 4): solution for node OAI.Problem346.zero_of_upward_grid. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_54.hex_e1.Def_FoulkesHowe
import Definitions.hex_b5.hex_6f.Def_OAI_RepresentationTheory_FoulkesHowe_Model
import Definitions.hex_a4.hex_38.Def_OAI_RepresentationTheory_FoulkesHowe_DegreeOne
import Definitions.hex_ee.hex_a2.Def_OAI_RepresentationTheory_FoulkesHowe_Functoriality
import Definitions.hex_01.hex_76.Def_OAI_RepresentationTheory_FoulkesHowe_LinearCase
import Definitions.hex_05.hex_48.Def_OAI_RepresentationTheory_FoulkesHowe_PermanentPairing
import Definitions.hex_d3.hex_9a.Def_OAI_RepresentationTheory_FoulkesHowe_SymmetricLift
import Definitions.hex_51.hex_30.Def_OAI_RepresentationTheory_FoulkesHowe_AlgebraEvaluation
import Definitions.hex_20.hex_be.Def_OAI_RepresentationTheory_FoulkesHowe_SymmetricDual
import Definitions.hex_42.hex_66.Def_OAI_RepresentationTheory_FoulkesHowe_TensorPresentation
import Definitions.hex_04.hex_d9.Def_OAI_RepresentationTheory_FoulkesHowe_FiniteDimension
import Definitions.hex_66.hex_4a.Def_OAI_RepresentationTheory_FoulkesHowe_MonomialMultilinear
import Definitions.hex_4c.hex_0e.Def_OAI_RepresentationTheory_FoulkesHowe_Spanning
import Definitions.hex_f9.hex_b1.Def_OAI_RepresentationTheory_FoulkesHowe_Actions
import Definitions.hex_e5.hex_3e.Def_OAI_RepresentationTheory_FoulkesHowe_Naturality
import Definitions.hex_9a.hex_6a.Def_OAI_RepresentationTheory_FoulkesHowe_DualEmbedding
import Definitions.hex_21.hex_9c.Def_OAI_RepresentationTheory_FoulkesHowe_PairingConstruction
import Definitions.hex_53.hex_67.Def_OAI_RepresentationTheory_FoulkesHowe_FoulkesMultilinear
import Definitions.hex_a7.hex_a8.Def_OAI_RepresentationTheory_FoulkesHowe_CanonicalMap
import Definitions.hex_21.hex_b1.Def_OAI_RepresentationTheory_FoulkesHowe_Multiplication
import Definitions.hex_b0.hex_26.Def_OAI_RepresentationTheory_FoulkesHowe_VanishingInduction
import Definitions.hex_b5.hex_66.Def_OAI_RepresentationTheory_FoulkesHowe_DiagonalCoefficient
import Definitions.hex_cc.hex_74.Def_OAI_RepresentationTheory_FoulkesHowe_FirstLabels
import Definitions.hex_a4.hex_82.Def_OAI_RepresentationTheory_FoulkesHowe_FlattenedForm
import Definitions.hex_e2.hex_d4.Def_OAI_RepresentationTheory_FoulkesHowe_MultilinearPolynomial
import Definitions.hex_d0.hex_5a.Def_OAI_RepresentationTheory_FoulkesHowe_BlockWeight
import Definitions.hex_c9.hex_f1.Def_OAI_RepresentationTheory_FoulkesHowe_FirstPolynomial
import Definitions.hex_cd.hex_c5.Def_OAI_RepresentationTheory_FoulkesHowe_PolynomialShift
import Definitions.hex_35.hex_eb.Def_OAI_RepresentationTheory_FoulkesHowe_FirstCounts
import Definitions.hex_61.hex_2a.Def_OAI_RepresentationTheory_FoulkesHowe_SlotDerivative
import Definitions.hex_9f.hex_6a.Def_OAI_RepresentationTheory_FoulkesHowe_TransferEndpoints
import Definitions.hex_d1.hex_83.Def_OAI_RepresentationTheory_FoulkesHowe_SecondLabels
import Definitions.hex_cb.hex_7d.Def_OAI_RepresentationTheory_FoulkesHowe_SecondSwap

-- ---- from OAI.RepresentationTheory.FoulkesHowe.GridCancellation ----
namespace OAI

open scoped BigOperators

namespace Problem346

/-- Reverse induction over a finite rectangular grid.  A zero at its upper corner
propagates to every point when a one-coordinate upward step can be cancelled. -/
theorem zero_of_upward_grid {ι M : Type*} [Fintype ι] [DecidableEq ι] [Zero M]
    (r : ℕ) (F : (ι → ℕ) → M)
    (hend : F (fun _ => r) = 0)
    (hstep : ∀ (c : ι → ℕ), (∀ i, c i ≤ r) → ∀ i, c i < r →
      F (Function.update c i (c i + 1)) = 0 → F c = 0)
    (c : ι → ℕ) (hc : ∀ i, c i ≤ r) : F c = 0 := by
  classical
  have aux : ∀ n : ℕ, ∀ c : ι → ℕ, (∀ i, c i ≤ r) →
      (∑ i, (r - c i)) = n → F c = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro c hc hn
      by_cases htop : ∀ i, c i = r
      · have heq : c = fun _ => r := funext htop
        simpa only [heq] using hend
      · push Not at htop
        obtain ⟨i, hi⟩ := htop
        have hir : c i < r := lt_of_le_of_ne (hc i) hi
        apply hstep c hc i hir
        let c' := Function.update c i (c i + 1)
        have hc' : ∀ j, c' j ≤ r := by
          intro j
          by_cases hji : j = i
          · subst j
            simp only [c', Function.update_self]
            omega
          · simpa only [c', Function.update_of_ne hji] using hc j
        have hlt : (∑ j, (r - c' j)) < n := by
          rw [← hn]
          apply Finset.sum_lt_sum
          · intro j hj
            by_cases hji : j = i
            · subst j
              simp only [c', Function.update_self]
              omega
            · simp only [c', Function.update_of_ne hji, le_refl]
          · refine ⟨i, Finset.mem_univ i, ?_⟩
            simp only [c', Function.update_self]
            omega
        exact ih _ hlt c' hc' rfl
  exact aux _ c hc rfl

end Problem346

end OAI

-- ---- platform node ----
open OAI OAI.Problem346
open scoped BigOperators


theorem solution : type_of% @_root_.OAI.Problem346.zero_of_upward_grid := @_root_.OAI.Problem346.zero_of_upward_grid
