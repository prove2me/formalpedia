-- Prove2me | solution 1 for StochMatchQuery.Union.claim_3_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:40:46.546575+00:00
-- url     : https://prove2.me/submissions/cfab3965-30a1-47b7-a280-b405c9962ffc

import Definitions.hex_89.hex_75.Def_StochMatchQuery_Union_Round
import Definitions.hex_0a.hex_4b.Def_StochMatchQuery_Union_Thresholds

section
open MeasureTheory ProbabilityTheory ProphetMatchingEFGT

namespace StochMatchQuery.Union
noncomputable section
open Classical

namespace Dev.C33

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem mem_vertices {S : Realization G} {e : Edge G} (he : e ∈ S) {v : V} (hv : v ∈ (e : Sym2 V)) :
    v ∈ vertices G S := by
  unfold vertices incident
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨e, by simp [he, hv]⟩

theorem mixed (M B' c : Realization G) (hB : IsMatching G B')
    (hc : component G (toggle G M B') c) (e f : Edge G) (heM : e ∈ M) (hec : e ∉ c)
    (hfc : f ∈ c) (hfM : f ∉ M) (v : V) (hve : v ∈ (e : Sym2 V)) (hvf : v ∈ (f : Sym2 V)) : False := by
  obtain ⟨_, hcS, _, hclosed⟩ := hc
  have hfS := hcS hfc
  unfold toggle at hfS
  rw [Finset.mem_symmDiff] at hfS
  have hfB : f ∈ B' := by tauto
  by_cases heB : e ∈ B'
  · have hne : e ≠ f := fun h => hfM (h ▸ heM)
    exact hB e heB f hfB hne v hve hvf
  · have heS : e ∈ toggle G M B' := by
      unfold toggle; rw [Finset.mem_symmDiff]; tauto
    exact hec (hclosed e heS ⟨v, mem_vertices hfc hvf, hve⟩)

end Dev.C33

open Dev.C33 in
theorem chk_claim_3_3 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (M B' : Realization G) (hM : IsMatching G M) (hB : IsMatching G B')
    (c : Realization G) (hc : component G (toggle G M B') c) : IsMatching G (toggle G M c) := by
  intro e he f hf hne v hve hvf
  have hcS : c ⊆ toggle G M B' := hc.2.1
  have key : ∀ g, g ∈ c → g ∉ M → g ∈ B' := by
    intro g hg hgM
    have := hcS hg
    unfold toggle at this
    rw [Finset.mem_symmDiff] at this
    tauto
  unfold toggle at he hf
  rw [Finset.mem_symmDiff] at he hf
  rcases he with ⟨heM, hec⟩ | ⟨hec, heM⟩ <;> rcases hf with ⟨hfM, hfc⟩ | ⟨hfc, hfM⟩
  · exact hM e heM f hfM hne v hve hvf
  · exact mixed M B' c hB hc e f heM hec hfc hfM v hve hvf
  · exact mixed M B' c hB hc f e hfM hfc hec heM v hvf hve
  · exact hB e (key e hec heM) f (key f hfc hfM) hne v hve hvf

end
end StochMatchQuery.Union
end

theorem solution : type_of% @StochMatchQuery.Union.chk_claim_3_3 := @StochMatchQuery.Union.chk_claim_3_3
