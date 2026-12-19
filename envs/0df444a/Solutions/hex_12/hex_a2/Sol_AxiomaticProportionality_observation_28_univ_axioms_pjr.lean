-- Prove2me | solution 1 for AxiomaticProportionality.observation_28_univ_axioms_pjr
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T13:36:19.429339+00:00
-- url     : https://prove2.me/submissions/0516bbba-eee9-46cc-8f4c-34534d5efbc6

import Mathlib
import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms

open AxiomaticProportionality

def P4AP28_I : Instance where
  n := 1
  n_pos := by norm_num
  C := {0, 1}
  A := fun _ => {0}
  A_subset := fun _ => by decide
  k := 1
  k_pos := by norm_num
  k_le_card := by decide

theorem solution :
    Monotonicity univNotion ∧ RobustnessToFullySatisfied univNotion ∧ IndependenceOfLosers univNotion ∧
      ¬LowerQuota univNotion := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro I W hW A' hA' _
    exact ⟨hW.1, trivial⟩
  · intro I W hW A' hA' _
    exact ⟨hW.1, trivial⟩
  · intro I W hW c hc h
    refine ⟨⟨?_, hW.1.2⟩, trivial⟩
    intro x hx
    exact Finset.mem_erase.2 ⟨fun e => (Finset.mem_sdiff.1 hc).2 (e ▸ hx), hW.1.1 hx⟩
  · intro h
    have hpl : P4AP28_I.IsPartyList := by
      refine ⟨{{0}, {1}}, ?_, ?_, ?_, ?_⟩
      · decide
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [Function.onFun]
      · decide
      · intro i; show ({0} : Finset ℕ) ∈ ({{0}, {1}} : Finset (Finset ℕ)); decide
    have hW : ({1} : Finset ℕ) ∈ univNotion P4AP28_I := ⟨⟨by decide, rfl⟩, trivial⟩
    have := (h P4AP28_I hpl hW).2 ⟨0, by decide⟩
    revert this
    decide
