-- Prove2me | solution 1 for TwoOptAllExp.TSP.completion_restriction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:31:58.995782+00:00
-- url     : https://prove2.me/submissions/b73c2851-d632-4de2-81ff-5e887a7aa5c1

import Mathlib
import Theorems.hex_0c.hex_4e.Thm_TwoOptAllExp_TSP_tourOf_isTour
import Definitions.hex_70.hex_7c.Def_TwoOptAllExp_TSP_OA_Basic
import Theorems.hex_8e.hex_18.Thm_TwoOptAllExp_TSP_statesOf_tourOf
import Theorems.hex_91.hex_7e.Thm_TwoOptAllExp_TSP_tau0_eq
import Definitions.hex_ac.hex_e0.Def_TwoOptAllExp_TSP_Construction

namespace TwoOptAllExp.TSP

section crFgen
variable {V : Type} [Fintype V] [DecidableEq V]

theorem crF_tour_mono {G G' : SimpleGraph V} (hle : G ≤ G') {H : Finset (Sym2 V)}
    (h : IsTourOf G H) : IsTourOf G' H := by
  obtain ⟨v, w, hw, he⟩ := h
  refine ⟨v, w.mapLe hle, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq] at hw ⊢
    refine ⟨(SimpleGraph.Walk.isCycle_mapLe hle).2 hw.1, ?_⟩
    rw [SimpleGraph.Walk.length_mapLe]; exact hw.2
  · rw [SimpleGraph.Walk.edges_mapLe_eq_edges]; exact he

theorem crF_tour_restrict {G G' : SimpleGraph V} {H : Finset (Sym2 V)}
    (h : IsTourOf G' H) (hsub : ∀ e ∈ H, e ∈ G.edgeSet) : IsTourOf G H := by
  obtain ⟨v, w, hw, he⟩ := h
  have hp : ∀ e ∈ w.edges, e ∈ G.edgeSet := by
    intro e hew; apply hsub; rw [← he]; exact List.mem_toFinset.2 hew
  refine ⟨v, w.transfer G hp, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq] at hw ⊢
    refine ⟨hw.1.transfer hp, ?_⟩
    rw [SimpleGraph.Walk.length_transfer]; exact hw.2
  · rw [SimpleGraph.Walk.edges_transfer]; exact he

end crFgen

variable {n : ℕ}

theorem crF_imp_iff (a b : (space n).Sol) (a' b' : (completedSpace n).Sol)
    (ha : a.1 = a'.1) (hb : b.1 = b'.1) :
    (space n).IsImprovingMove a b ↔ (completedSpace n).IsImprovingMove a' b' := by
  obtain ⟨a, _⟩ := a; obtain ⟨b, _⟩ := b; obtain ⟨a', _⟩ := a'; obtain ⟨b', _⟩ := b'
  simp only at ha hb; subst ha hb
  exact Iff.rfl

/-- Weight of a `G_n`-edge is at most `M`. -/
theorem crF_wG (hn : 1 ≤ n) (e : Sym2 (Vtx n)) (he : e ∈ (G n).edgeSet) :
    weight n e ≤ maxWeight n := by
  induction e using Sym2.ind with
  | h u v =>
    have hadj : (G n).Adj u v := he
    rw [G_adj_iff n hn] at hadj
    rw [weight_mk n hn]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hadj
    rw [hw]; exact wtP_le_maxWeight hn hw

/-- Weight of a non-`G_n` edge of the complete graph is `2M + 1`. -/
theorem crF_wnG (hn : 1 ≤ n) (e : Sym2 (Vtx n)) (he : e ∈ (⊤ : SimpleGraph (Vtx n)).edgeSet)
    (hne : e ∉ (G n).edgeSet) : weight n e = 2 * maxWeight n + 1 := by
  induction e using Sym2.ind with
  | h u v =>
    have hnadj : ¬ (G n).Adj u v := hne
    rw [G_adj_iff n hn] at hnadj
    rw [weight_mk n hn]
    cases h : wtP n u.1 v.1 with
    | none => rfl
    | some w => rw [h] at hnadj; simp at hnadj

/-- Improving 2-swaps from a `G_n`-tour in `G'_n` stay inside `G_n`. -/
theorem crF_stay (hn : 1 ≤ n) (τ σ : (completedSpace n).Sol) (hτ : IsTourOf (G n) τ.1)
    (h : (completedSpace n).IsImprovingMove τ σ) : IsTourOf (G n) σ.1 := by
  apply crF_tour_restrict σ.2
  intro f hf
  by_contra hfG
  obtain ⟨hnb, hgain⟩ := h
  obtain ⟨E₁, E₂, hc, hk, hsub, hσ⟩ := hnb
  have hgain' : edgeSetWeight (weight n) σ.1 < edgeSetWeight (weight n) τ.1 := by
    have hg : (completedSpace n).obj σ < (completedSpace n).obj τ := by
      simpa [SearchSpace.gain, tspSpace] using hgain
    change ((edgeSetWeight (weight n) σ.1 : ℕ) : ℤ) < (edgeSetWeight (weight n) τ.1 : ℤ) at hg
    exact_mod_cast hg
  have hfT : f ∈ (⊤ : SimpleGraph (Vtx n)).edgeSet := σ.2.subset f hf
  have hwf := crF_wnG hn f hfT hfG
  have hfnot : f ∉ τ.1 \ E₁ := by
    intro hm; exact hfG (hτ.subset f (Finset.mem_sdiff.1 hm).1)
  have hsub2 : insert f (τ.1 \ E₁) ⊆ σ.1 := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hf
    · rw [hσ]; exact Finset.mem_union_left _ hx
  have h1 : ∑ e ∈ insert f (τ.1 \ E₁), weight n e ≤ ∑ e ∈ σ.1, weight n e :=
    Finset.sum_le_sum_of_subset hsub2
  rw [Finset.sum_insert hfnot] at h1
  have h2 : ∑ e ∈ τ.1 \ E₁, weight n e + ∑ e ∈ E₁, weight n e = ∑ e ∈ τ.1, weight n e :=
    Finset.sum_sdiff hsub
  have h3 : ∑ e ∈ E₁, weight n e ≤ E₁.card * maxWeight n := by
    have := Finset.sum_le_sum (s := E₁) (f := fun e => weight n e) (g := fun _ => maxWeight n)
      (fun e he => crF_wG hn e (hτ.subset e (hsub he)))
    simpa using this
  have h4 : E₁.card * maxWeight n ≤ 2 * maxWeight n := Nat.mul_le_mul_right _ hk
  unfold edgeSetWeight at hgain'
  omega

theorem completion_restriction_proof (n : ℕ) (hn : 1 ≤ n) :
    IsTourOf (G n) (tau0 n) ∧
    (∀ (ℓ : ℕ) (t : ℕ → (completedSpace n).Sol),
      (t 0).1 = tau0 n → (completedSpace n).IsImprovingSeq ℓ t →
        ∃ t' : ℕ → (space n).Sol, (space n).IsImprovingSeq ℓ t' ∧
          ∀ j ≤ ℓ, (t' j).1 = (t j).1) ∧
    (∀ (ℓ : ℕ) (t : ℕ → (space n).Sol), (space n).IsImprovingSeq ℓ t →
      ∃ t' : ℕ → (completedSpace n).Sol, (completedSpace n).IsImprovingSeq ℓ t' ∧
        ∀ j ≤ ℓ, (t' j).1 = (t j).1) ∧
    (∀ (τ : (space n).Sol) (τ' : (completedSpace n).Sol), τ.1 = τ'.1 →
      ((space n).IsLocalOpt τ ↔ (completedSpace n).IsLocalOpt τ')) := by
  have hzA : IsAssignment n (fun _ => 0) := by
    intro v; refine ⟨fun _ => ?_, fun _ => rfl⟩
    cases v <;> simp [Var.numValues]
  have hzV : ValidStates n (fun _ => 0) := by
    intro i _ _; simp
  have h0 : IsTourOf (G n) (tau0 n) := by
    rw [tau0_eq n hn]; exact tourOf_isTour n hn _ hzA hzV
  refine ⟨h0, ?_, ?_, ?_⟩
  · intro ℓ t ht0 hseq
    have htour : ∀ j ≤ ℓ, IsTourOf (G n) (t j).1 := by
      intro j
      induction j with
      | zero => intro _; rw [ht0]; exact h0
      | succ j ih =>
        intro hj
        exact crF_stay hn (t j) (t (j + 1)) (ih (by omega)) (hseq j (by omega))
    refine ⟨fun j => ⟨(t (min j ℓ)).1, htour _ (min_le_right _ _)⟩, ?_, ?_⟩
    · intro j hj
      refine (crF_imp_iff _ _ (t j) (t (j + 1)) ?_ ?_).2 (hseq j hj)
      · simp [min_eq_left (le_of_lt hj)]
      · simp [min_eq_left (Nat.succ_le_of_lt hj)]
    · intro j hj; simp [min_eq_left hj]
  · intro ℓ t hseq
    refine ⟨fun j => ⟨(t j).1, crF_tour_mono le_top (t j).2⟩, ?_, fun j _ => rfl⟩
    intro j hj
    exact (crF_imp_iff (t j) (t (j + 1)) _ _ rfl rfl).1 (hseq j hj)
  · intro τ τ' hττ'
    constructor
    · intro hloc σ' hσ'
      by_contra hpos
      push Not at hpos
      have himp : (completedSpace n).IsImprovingMove τ' σ' := ⟨hσ', hpos⟩
      have hσG : IsTourOf (G n) σ'.1 := crF_stay hn τ' σ' (hττ' ▸ τ.2) himp
      have := (crF_imp_iff τ ⟨σ'.1, hσG⟩ τ' σ' hττ' rfl).2 himp
      exact absurd this.2 (not_lt.2 (hloc _ this.1))
    · intro hloc σ hσ
      by_contra hpos
      push Not at hpos
      have himp : (space n).IsImprovingMove τ σ := ⟨hσ, hpos⟩
      have := (crF_imp_iff τ σ τ' ⟨σ.1, crF_tour_mono le_top σ.2⟩ hττ' rfl).1 himp
      exact absurd this.2 (not_lt.2 (hloc _ this.1))

end TwoOptAllExp.TSP

open TwoOptAllExp.TSP in
theorem solution (n : ℕ) (hn : 1 ≤ n) :
    IsTourOf (G n) (tau0 n) ∧
    (∀ (ℓ : ℕ) (t : ℕ → (completedSpace n).Sol),
      (t 0).1 = tau0 n → (completedSpace n).IsImprovingSeq ℓ t →
        ∃ t' : ℕ → (space n).Sol, (space n).IsImprovingSeq ℓ t' ∧
          ∀ j ≤ ℓ, (t' j).1 = (t j).1) ∧
    (∀ (ℓ : ℕ) (t : ℕ → (space n).Sol), (space n).IsImprovingSeq ℓ t →
      ∃ t' : ℕ → (completedSpace n).Sol, (completedSpace n).IsImprovingSeq ℓ t' ∧
        ∀ j ≤ ℓ, (t' j).1 = (t j).1) ∧
    (∀ (τ : (space n).Sol) (τ' : (completedSpace n).Sol), τ.1 = τ'.1 →
      ((space n).IsLocalOpt τ ↔ (completedSpace n).IsLocalOpt τ')) := by
  apply TwoOptAllExp.TSP.completion_restriction_proof <;> assumption
