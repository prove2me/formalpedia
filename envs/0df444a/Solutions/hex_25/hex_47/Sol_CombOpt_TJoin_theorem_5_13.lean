-- Prove2me | solution 1 for CombOpt.TJoin.theorem_5_13
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:21:40.602612+00:00
-- url     : https://prove2.me/submissions/570fa82c-80d9-49a8-9833-ab02fb7e187a

import Mathlib
import Definitions.hex_b7.hex_a1.Def_CombOpt_TJoin_Graph
import Definitions.hex_ed.hex_e1.Def_CombOpt_TJoin_Graph_cut
import Definitions.hex_61.hex_08.Def_CombOpt_TJoin_Graph_IsPerfectMatching
import Definitions.hex_bb.hex_7a.Def_CombOpt_TJoin_Graph_minPerfectMatchingWeight
import Definitions.hex_a7.hex_6c.Def_CombOpt_TJoin_Graph_IsFeasible513
import Definitions.hex_be.hex_3a.Def_CombOpt_TJoin_Graph_lpValue513
import Theorems.hex_81.hex_6d.Thm_CombOpt_MatchingPolytope_theorem_6_3
open CombOpt.TJoin Set
open scoped Matrix

theorem solution {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : CombOpt.TJoin.Graph V E) (hloop : ∀ e : E, ¬ (G.ends e).IsDiag) (c : E → ℝ) :
    ((∃ M : Finset E, G.IsPerfectMatching M) ↔ ∃ x : E → ℝ, G.IsFeasible513 x) ∧
      ((∃ M : Finset E, G.IsPerfectMatching M) → G.minPerfectMatchingWeight c = G.lpValue513 c) := by
  classical
  let H : CombOpt.MatchingPolytope.Graph V E := ⟨G.ends⟩
  let cv := @CombOpt.MatchingPolytope.charVec E
  have pm (M) : H.IsPerfectMatching M ↔ G.IsPerfectMatching M := by
    have same (v : V) {d₁ d₂ : DecidablePred (fun e => v ∈ G.ends e)} : @Finset.filter E (fun e => v ∈ G.ends e) d₁ M = @Finset.filter E (fun e => v ∈ G.ends e) d₂ M := by ext e; simp
    constructor
    · rintro ⟨ind,cover⟩ v; obtain ⟨e,he,hev⟩ := cover v
      apply le_antisymm
      · exact (same v).symm ▸ ind v
      · apply Finset.card_pos.mpr; exact ⟨e,Finset.mem_filter.mpr ⟨he,hev⟩⟩
    · intro h; constructor
      · intro v; dsimp [H]; rw [same v (d₂ := inferInstance)]; exact (h v).le
      · intro v; have ht := Finset.card_pos.mp (show 0 < (M.filter (fun e => v ∈ G.ends e)).card by rw [h v]; decide); obtain ⟨e,he⟩ := ht; exact ⟨e,Finset.mem_filter.mp he⟩
  have cutEq (A) : H.cut A = G.cut A := by ext e; simp [CombOpt.MatchingPolytope.Graph.cut,CombOpt.TJoin.Graph.cut,H,and_comm]
  have feas (x) : x ∈ H.system63 ↔ G.IsFeasible513 x := by
    change (_ ∧ _ ∧ _) ↔ _; simp only [cutEq]; constructor
    · rintro ⟨deg,odd,nn⟩; refine ⟨deg,fun A ha diff => odd A ?_ ha,nn⟩; by_contra! small
      have one : A.card = 1 := by obtain ⟨m,hm⟩ := ha; omega
      obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp one; exact diff v rfl
    · rintro ⟨deg,odd,nn⟩; refine ⟨deg,fun A _ ha => ?_,nn⟩; by_cases p : ∀ v : V, G.cut A ≠ G.cut {v}
      · exact odd A ha p
      · push_neg at p; obtain ⟨v,hv⟩ := p; rw [hv,deg]
  let S : Set (E → ℝ) := {x | ∃ M, G.IsPerfectMatching M ∧ x = cv M}
  have ps : {x | ∃ M, H.IsPerfectMatching M ∧ x = cv M} = S := by ext; simp only [S,mem_setOf_eq,pm]
  have eq : convexHull ℝ S = H.system63 := by rw [← ps]; exact CombOpt.MatchingPolytope.theorem_6_3 H hloop
  have charFeas (M) (hM : G.IsPerfectMatching M) := (feas (cv M)).mp (eq ▸ subset_convexHull ℝ S (show cv M ∈ S from ⟨M,hM,rfl⟩))
  constructor
  · constructor
    · rintro ⟨M,hM⟩; exact ⟨_,charFeas M hM⟩
    · rintro ⟨x,hx⟩; by_contra! h; have empty : S = ∅ := by ext z; simp [S,h]
      have hm := (feas x).mpr hx; rw [← eq,empty,convexHull_empty] at hm; exact hm
  · rintro ⟨M₀,hM₀⟩; let Ms := Finset.univ.filter G.IsPerfectMatching
    obtain ⟨M,hM,minimal⟩ := Ms.exists_min_image (fun M => ∑ e ∈ M, c e) ⟨M₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hM₀⟩⟩
    have mm := (Finset.mem_filter.mp hM).2
    let v := ∑ e ∈ M,c e
    have calcCost (J : Finset E) : c ⬝ᵥ cv J = ∑ e ∈ J,c e := by simp [dotProduct,cv,CombOpt.MatchingPolytope.charVec,mul_ite]
    have lower : convexHull ℝ S ⊆ {x | v ≤ c ⬝ᵥ x} := by
      apply convexHull_min
      · rintro x ⟨J,hJ,rfl⟩; change v ≤ c ⬝ᵥ cv J; rw [calcCost]; exact minimal J (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hJ⟩)
      · intro x hx y hy a b ha hb hab; change v ≤ c ⬝ᵥ (a • x + b • y); rw [dotProduct_add,dotProduct_smul,dotProduct_smul]; change v ≤ a*(c ⬝ᵥ x)+b*(c ⬝ᵥ y); change v ≤ c ⬝ᵥ x at hx; change v ≤ c ⬝ᵥ y at hy; nlinarith [mul_nonneg ha (sub_nonneg.mpr hx),mul_nonneg hb (sub_nonneg.mpr hy),congrArg (· * v) hab]
    have left : G.minPerfectMatchingWeight c = (v : EReal) := by
      apply le_antisymm (iInf_le_of_le M (iInf_le _ mm)); apply le_iInf; intro J; apply le_iInf; intro hJ; exact EReal.coe_le_coe_iff.mpr (minimal J (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hJ⟩))
    rw [left]; apply le_antisymm
    · apply le_iInf; intro x; apply le_iInf; intro hx; exact EReal.coe_le_coe_iff.mpr (lower (eq.symm ▸ (feas x).mpr hx))
    · exact (show G.lpValue513 c ≤ ((c ⬝ᵥ cv M : ℝ) : EReal) from iInf_le_of_le (cv M) (iInf_le _ (charFeas M mm))).trans_eq (congrArg Real.toEReal (calcCost M))
