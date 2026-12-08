-- Prove2me | solution 1 for PottsCIZeroFree.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @ANON CHIHAYA
-- created : 2026-12-08T09:07:49.986478+00:00
-- url     : https://prove2.me/submissions/02233b65-0997-4532-8412-c2317bfa888b

import Mathlib
import Definitions.hex_7b.hex_7a.Def_mm_transport
import Definitions.hex_dc.hex_43.Def_PottsCIZeroFree_normPinnedPoly
import Definitions.hex_5e.hex_59.Def_PottsCIZeroFree_CouplingIndependent
import Definitions.hex_1c.hex_a1.Def_PottsCIZeroFree_softKernel

open Classical

set_option linter.unusedSectionVars false

namespace PottsCIZeroFree

section L44Generic

variable {W : Type*} [Fintype W] {q : ℕ} {ι : Type*} [Fintype ι]

/-- The edges of `E` that are monochromatic under `X`. -/
noncomputable def l44MonoFree (E : SimpleGraph W) (X : W → Fin q) : Finset (Sym2 W) :=
  E.edgeFinset.filter (fun e => (e.map X).IsDiag)

/-- The labeled constraints violated by `X`. -/
noncomputable def l44MonoLab (lab : ι → W × Fin q) (X : W → Fin q) : Finset ι :=
  Finset.univ.filter (fun i => X (lab i).1 = (lab i).2)

theorem l44_satEdges_card (E : SimpleGraph W) (X : W → Fin q) :
    (satEdges E X).card + (l44MonoFree E X).card = E.edgeFinset.card := by
  unfold satEdges l44MonoFree
  rw [add_comm]
  exact Finset.card_filter_add_card_filter_not _

theorem l44_satLabels_card (lab : ι → W × Fin q) (X : W → Fin q) :
    (satLabels lab X).card + (l44MonoLab lab X).card = Fintype.card ι := by
  unfold satLabels l44MonoLab
  rw [add_comm]
  exact Finset.card_filter_add_card_filter_not _

/-- Given that the active edges are edges of `E` (witnessed by some coloring `X₀` satisfying
them), `A` consists of constraints satisfied by `X` iff `X` is feasible for `F_A`. -/
theorem l44_feasible_iff (E : SimpleGraph W) (lab : ι → W × Fin q) (X X₀ : W → Fin q)
    (A : Finset (Sym2 W) × Finset ι) (h0 : A.1 ⊆ satEdges E X₀) :
    (A.1 ⊆ satEdges E X ∧ A.2 ⊆ satLabels lab X) ↔
      IsFeasible (activeGraph E A.1) (activeList lab A.2) X := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun u v huv => ?_, fun u => ?_⟩
    · rw [activeGraph, SimpleGraph.inf_adj, SimpleGraph.fromEdgeSet_adj] at huv
      have := h1 huv.2.1
      simp only [satEdges, Finset.mem_filter, Sym2.map_mk, Sym2.mk_isDiag_iff] at this
      exact this.2
    · simp only [activeList, Set.mem_ofPred_eq]
      intro i hi hlab
      have := h2 hi
      simp only [satLabels, Finset.mem_filter, Finset.mem_univ, true_and] at this
      rw [hlab] at this
      exact this rfl
  · rintro ⟨h1, h2⟩
    refine ⟨fun e he => ?_, fun i hi => ?_⟩
    · have heE := h0 he
      induction e using Sym2.ind with
      | h u v =>
        simp only [satEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet] at heE
        simp only [satEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet, Sym2.map_mk, Sym2.mk_isDiag_iff]
        refine ⟨heE.1, h1 u v ?_⟩
        rw [activeGraph, SimpleGraph.inf_adj, SimpleGraph.fromEdgeSet_adj]
        exact ⟨heE.1, he, heE.1.ne⟩
    · simp only [satLabels, Finset.mem_filter, Finset.mem_univ, true_and]
      intro h
      have h2' := h2 (lab i).1
      simp only [activeList, Set.mem_ofPred_eq] at h2'
      exact h2' i hi (by rw [h])

end L44Generic

section L44Pinned

variable {V : Type*} [Fintype V]

theorem l44_pin_subset (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q)
    (φ : {v // v ∉ Λ} → Fin q) :
    {e : Sym2 V | e ∈ G.edgeSet ∧ (∀ v ∈ e, v ∈ Λ) ∧ (e.map τ).IsDiag} ⊆
      {e : Sym2 V | e ∈ G.edgeSet ∧ (e.map (extend Λ τ φ)).IsDiag} := by
  rintro e ⟨he, hΛ, hd⟩
  refine ⟨he, ?_⟩
  induction e using Sym2.ind with
  | h a b =>
    have ha : a ∈ Λ := hΛ a (Sym2.mem_mk_left a b)
    have hb : b ∈ Λ := hΛ b (Sym2.mem_mk_right a b)
    simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd ⊢
    simp [extend, ha, hb, hd]

/-- `pinExp` counts the monochromatic free edges plus the violated labeled free–pinned
constraints. -/
theorem l44_pinExp_eq (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q)
    (σ : {v // v ∉ Λ} → Fin q) :
    pinExp G Λ τ σ =
      (l44MonoFree (freeGraph G Λ) σ).card + (l44MonoLab (fpLabel G Λ τ) σ).card := by
  have hsub := l44_pin_subset G Λ τ σ
  have h1 : pinExp G Λ τ σ =
      ({e : Sym2 V | e ∈ G.edgeSet ∧ (e.map (extend Λ τ σ)).IsDiag} \
        {e : Sym2 V | e ∈ G.edgeSet ∧ (∀ v ∈ e, v ∈ Λ) ∧ (e.map τ).IsDiag}).ncard := by
    rw [Set.ncard_sdiff hsub]
    rfl
  rw [h1, ← Set.ncard_inter_add_ncard_sdiff_eq_ncard _ {e : Sym2 V | ∀ v ∈ e, v ∉ Λ}]
  have hinj3 : Function.Injective (Sym2.map (Subtype.val : {v // v ∉ Λ} → V)) :=
    Sym2.map.injective Subtype.val_injective
  have hinj4 : Function.Injective (fun i : FPEdge G Λ => s(i.1.1, i.1.2)) := by
    rintro ⟨⟨u, p⟩, hu, hp, _⟩ ⟨⟨u', p'⟩, hu', hp', _⟩ hij
    simp only [Sym2.eq_iff] at hij
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hp' hu
  have h3 : ({e : Sym2 V | e ∈ G.edgeSet ∧ (e.map (extend Λ τ σ)).IsDiag} \
        {e : Sym2 V | e ∈ G.edgeSet ∧ (∀ v ∈ e, v ∈ Λ) ∧ (e.map τ).IsDiag}) ∩
        {e : Sym2 V | ∀ v ∈ e, v ∉ Λ} =
      Sym2.map Subtype.val ''
        ((l44MonoFree (freeGraph G Λ) σ : Finset (Sym2 {v // v ∉ Λ})) :
          Set (Sym2 {v // v ∉ Λ})) := by
    ext e
    constructor
    · intro he
      induction e using Sym2.ind with
      | h a b =>
        obtain ⟨⟨⟨hadj, hd⟩, -⟩, hq⟩ := he
        simp only [Set.mem_ofPred_eq, Sym2.mem_iff, forall_eq_or_imp, forall_eq] at hq
        refine ⟨s(⟨a, hq.1⟩, ⟨b, hq.2⟩), ?_, rfl⟩
        simp only [SimpleGraph.mem_edgeSet, Sym2.map_mk, Sym2.mk_isDiag_iff, extend,
          hq.1, hq.2, dif_neg, not_false_eq_true] at hadj hd
        refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2 ?_, ?_⟩)
        · exact hadj
        · rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
          exact hd
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | h a b =>
        obtain ⟨he1, he2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 he')
        have hadj : G.Adj a.1 b.1 := SimpleGraph.mem_edgeFinset.1 he1
        rw [Sym2.map_mk, Sym2.mk_isDiag_iff] at he2
        simp [Set.mem_sdiff, extend, a.2, b.2, hadj, he2]
  have h4 : ({e : Sym2 V | e ∈ G.edgeSet ∧ (e.map (extend Λ τ σ)).IsDiag} \
        {e : Sym2 V | e ∈ G.edgeSet ∧ (∀ v ∈ e, v ∈ Λ) ∧ (e.map τ).IsDiag}) \
        {e : Sym2 V | ∀ v ∈ e, v ∉ Λ} =
      (fun i : FPEdge G Λ => s(i.1.1, i.1.2)) ''
        ((l44MonoLab (fpLabel G Λ τ) σ : Finset (FPEdge G Λ)) : Set (FPEdge G Λ)) := by
    ext e
    constructor
    · intro he
      induction e using Sym2.ind with
      | h a b =>
        obtain ⟨⟨⟨hadj, hd⟩, hnot⟩, hnq⟩ := he
        simp only [Set.mem_ofPred_eq, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
          Sym2.map_mk, Sym2.mk_isDiag_iff, SimpleGraph.mem_edgeSet] at hnot hnq hd hadj
        by_cases ha : a ∈ Λ <;> by_cases hb : b ∈ Λ
        · exfalso
          simp only [extend, ha, hb, dif_pos] at hd
          exact hnot ⟨hadj, ⟨ha, hb⟩, hd⟩
        · refine ⟨⟨(b, a), hb, ha, hadj.symm⟩, ?_, Sym2.eq_swap⟩
          simp only [extend, ha, hb, dif_pos, dif_neg, not_false_eq_true] at hd
          exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hd.symm⟩)
        · refine ⟨⟨(a, b), ha, hb, hadj⟩, ?_, rfl⟩
          simp only [extend, ha, hb, dif_pos, dif_neg, not_false_eq_true] at hd
          exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩)
        · exact absurd ⟨ha, hb⟩ hnq
    · rintro ⟨⟨⟨u, p⟩, hu, hp, hadj⟩, hi, rfl⟩
      have hi' : σ ⟨u, hu⟩ = τ p := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
      simp [Set.mem_sdiff, extend, hu, hp, hadj, hi']
  rw [h3, h4, Set.ncard_image_of_injective _ hinj3, Set.ncard_image_of_injective _ hinj4,
    Set.ncard_coe_finset, Set.ncard_coe_finset]

/-- The total number of constraints: free edges plus labeled free–pinned edges. -/
noncomputable def l44M (G : SimpleGraph V) (Λ : Set V) : ℕ :=
  (freeGraph G Λ).edgeFinset.card + Fintype.card (FPEdge G Λ)

theorem l44_identity (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q)
    (σ : {v // v ∉ Λ} → Fin q) :
    pinExp G Λ τ σ + (satEdges (freeGraph G Λ) σ).card + (satLabels (fpLabel G Λ τ) σ).card =
      l44M G Λ := by
  rw [l44_pinExp_eq]
  have e1 := l44_satEdges_card (freeGraph G Λ) σ
  have e2 := l44_satLabels_card (fpLabel G Λ τ) σ
  unfold l44M
  omega

theorem l44_term (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (x : ℝ)
    (A : Finset (Sym2 {v // v ∉ Λ}) × Finset (FPEdge G Λ)) (σ : {v // v ∉ Λ} → Fin q) :
    pinnedGibbs G Λ τ x σ * actProb (freeGraph G Λ) (fpLabel G Λ τ) x σ A =
      if A.1 ⊆ satEdges (freeGraph G Λ) σ ∧ A.2 ⊆ satLabels (fpLabel G Λ τ) σ then
        (1 - x) ^ (A.1.card + A.2.card) * x ^ (l44M G Λ - (A.1.card + A.2.card)) /
          normPinnedAt G Λ τ x
      else 0 := by
  unfold actProb pinnedGibbs
  split_ifs with h
  · have hid := l44_identity G Λ τ σ
    have c1 := Finset.card_le_card h.1
    have c2 := Finset.card_le_card h.2
    rw [show l44M G Λ - (A.1.card + A.2.card) = pinExp G Λ τ σ +
        (((satEdges (freeGraph G Λ) σ).card - A.1.card) +
          ((satLabels (fpLabel G Λ τ) σ).card - A.2.card)) by omega, pow_add]
    ring
  · ring

end L44Pinned

end PottsCIZeroFree

open PottsCIZeroFree in
theorem solution (q : ℕ) (hq : 0 < q) {V : Type*} [Fintype V] (G : SimpleGraph V)
    (Λ : Set V) (τ : V → Fin q) (x : ℝ) (hx : x ∈ Set.Ioc (0 : ℝ) 1)
    (A : Finset (Sym2 {v // v ∉ Λ}) × Finset (FPEdge G Λ))
    (hA : 0 < ∑ σ, pinnedGibbs G Λ τ x σ * actProb (freeGraph G Λ) (fpLabel G Λ τ) x σ A) :
    ∀ σ, pinnedGibbs G Λ τ x σ * actProb (freeGraph G Λ) (fpLabel G Λ τ) x σ A /
        (∑ σ', pinnedGibbs G Λ τ x σ' * actProb (freeGraph G Λ) (fpLabel G Λ τ) x σ' A) =
      if IsFeasible (activeGraph (freeGraph G Λ) A.1) (activeList (fpLabel G Λ τ) A.2) σ then
        1 / (Set.ncard {σ' | IsFeasible (activeGraph (freeGraph G Λ) A.1)
          (activeList (fpLabel G Λ τ) A.2) σ'} : ℝ)
      else 0 := by
  intro σ
  obtain ⟨σ₀, -, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA.ne'
  have hsub : A.1 ⊆ satEdges (freeGraph G Λ) σ₀ := by
    have h0' : actProb (freeGraph G Λ) (fpLabel G Λ τ) x σ₀ A ≠ 0 := right_ne_zero_of_mul h0
    unfold actProb at h0'
    split_ifs at h0' with hc
    · exact hc.1
    · exact absurd rfl h0'
  have key : ∀ σ', pinnedGibbs G Λ τ x σ' * actProb (freeGraph G Λ) (fpLabel G Λ τ) x σ' A =
      if IsFeasible (activeGraph (freeGraph G Λ) A.1) (activeList (fpLabel G Λ τ) A.2) σ' then
        (1 - x) ^ (A.1.card + A.2.card) * x ^ (l44M G Λ - (A.1.card + A.2.card)) /
          normPinnedAt G Λ τ x
      else 0 := by
    intro σ'
    rw [l44_term]
    by_cases hF : IsFeasible (activeGraph (freeGraph G Λ) A.1) (activeList (fpLabel G Λ τ) A.2) σ'
    · rw [if_pos ((l44_feasible_iff _ _ σ' σ₀ A hsub).mpr hF), if_pos hF]
    · rw [if_neg (fun h => hF ((l44_feasible_iff _ _ σ' σ₀ A hsub).mp h)), if_neg hF]
  have hN : Set.ncard {σ' | IsFeasible (activeGraph (freeGraph G Λ) A.1)
      (activeList (fpLabel G Λ τ) A.2) σ'} =
      (Finset.univ.filter (fun σ' => IsFeasible (activeGraph (freeGraph G Λ) A.1)
        (activeList (fpLabel G Λ τ) A.2) σ')).card := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter_univ]
  have hsum : (∑ σ', pinnedGibbs G Λ τ x σ' * actProb (freeGraph G Λ) (fpLabel G Λ τ) x σ' A) =
      ((Finset.univ.filter (fun σ' => IsFeasible (activeGraph (freeGraph G Λ) A.1)
        (activeList (fpLabel G Λ τ) A.2) σ')).card : ℝ) *
        ((1 - x) ^ (A.1.card + A.2.card) * x ^ (l44M G Λ - (A.1.card + A.2.card)) /
          normPinnedAt G Λ τ x) := by
    rw [Finset.sum_congr rfl (fun σ' _ => key σ'), Finset.sum_ite, Finset.sum_const,
      Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  rw [hsum] at hA
  rw [hsum, key σ, hN]
  have hC := right_ne_zero_of_mul hA.ne'
  generalize ((1 - x) ^ (A.1.card + A.2.card) * x ^ (l44M G Λ - (A.1.card + A.2.card)) /
    normPinnedAt G Λ τ x) = C at hC ⊢
  split_ifs
  · rw [mul_comm _ C, ← div_div, div_self hC]
  · rw [zero_div]
