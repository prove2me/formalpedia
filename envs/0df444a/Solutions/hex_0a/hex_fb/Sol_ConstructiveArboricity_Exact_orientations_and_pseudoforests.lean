-- Prove2me | solution 1 for ConstructiveArboricity.Exact.orientations_and_pseudoforests
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-12-01T13:58:48.020163+00:00
-- url     : https://prove2.me/submissions/dec39f8d-7ba5-47d2-88f0-777eb5f19fb1

import Mathlib
import Definitions.hex_f8.hex_b4.Def_ConstructiveArboricity_Exact_Graph

open Classical

namespace SolCA
open ConstructiveArboricity.Exact SimpleGraph

variable (G : Graph)

noncomputable def eInF (T : Set (Fin G.m)) (W : Set (Fin G.n)) : ℕ :=
  (Finset.univ.filter (fun e => e ∈ T ∧ (G.ends e).1 ∈ W ∧ (G.ends e).2 ∈ W)).card

variable {G}

lemma onEdges_adj {T : Set (Fin G.m)} {u v : Fin G.n} :
    (G.onEdges T).Adj u v ↔ ∃ e ∈ T, ((G.ends e).1 = u ∧ (G.ends e).2 = v) ∨
      ((G.ends e).1 = v ∧ (G.ends e).2 = u) := by
  unfold Graph.onEdges
  rw [fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨e, he, h⟩, -⟩
    rw [Graph.edge, Sym2.eq_iff] at h; exact ⟨e, he, h⟩
  · rintro ⟨e, he, h⟩
    have hl := G.noLoops e
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1; subst h2
      exact ⟨⟨e, he, rfl⟩, hl⟩
    · subst h1; subst h2
      exact ⟨⟨e, he, Sym2.eq_swap⟩, fun h => hl h.symm⟩

lemma ends_adj {T : Set (Fin G.m)} {e : Fin G.m} (he : e ∈ T) :
    (G.onEdges T).Adj (G.ends e).1 (G.ends e).2 :=
  onEdges_adj.2 ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩

lemma ends_eq {e e' : Fin G.m} (h1 : (G.ends e).1 = (G.ends e').1)
    (h2 : (G.ends e).2 = (G.ends e').2) : e = e' := by
  apply G.simple; simp only [h1, h2]

lemma ends_eq' {e e' : Fin G.m} (h1 : (G.ends e).1 = (G.ends e').2)
    (h2 : (G.ends e).2 = (G.ends e').1) : e = e' := by
  apply G.simple; simp only [h1, h2]; exact Sym2.eq_swap

lemma pairs_card (S : Set (Fin G.m)) (s : Finset (Fin G.n))
    {inst : DecidablePred (fun p : Fin G.n × Fin G.n => (G.onEdges S).Adj p.1 p.2)} :
    (@Finset.filter _ (fun p => (G.onEdges S).Adj p.1 p.2) inst
      (s ×ˢ s)).card = 2 * eInF G S ↑s := by
  set A := Finset.univ.filter
    (fun e => e ∈ S ∧ (G.ends e).1 ∈ (↑s : Set (Fin G.n)) ∧ (G.ends e).2 ∈ (↑s : Set (Fin G.n)))
  let g : Fin G.m × Bool → Fin G.n × Fin G.n := fun q =>
    if q.2 then ((G.ends q.1).1, (G.ends q.1).2) else ((G.ends q.1).2, (G.ends q.1).1)
  have hg : Function.Injective g := by
    rintro ⟨e, b⟩ ⟨e', b'⟩ h
    have hl := G.noLoops e
    cases b <;> cases b' <;> simp only [g, Prod.mk.injEq, Bool.false_eq_true, if_false,
      if_true] at h
    · rw [ends_eq h.2 h.1]
    · have := ends_eq' h.2 h.1; subst this
      exact absurd h.2 hl
    · have := ends_eq' h.1 h.2; subst this
      exact absurd h.1 hl
    · rw [ends_eq h.1 h.2]
  have hset : @Finset.filter _ (fun p => (G.onEdges S).Adj p.1 p.2) inst
      (s ×ˢ s) = (A ×ˢ (Finset.univ : Finset Bool)).image g := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, onEdges_adj, A,
      Finset.mem_univ, true_and, and_true, Finset.mem_coe, Prod.exists]
    constructor
    · rintro ⟨⟨hu, hv⟩, e, he, h | h⟩
      · refine ⟨e, true, ⟨he, h.1 ▸ hu, h.2 ▸ hv⟩, ?_⟩
        simp [g, ← h.1, ← h.2]
      · refine ⟨e, false, ⟨he, h.1 ▸ hv, h.2 ▸ hu⟩, ?_⟩
        simp [g, ← h.1, ← h.2]
    · rintro ⟨e, b, ⟨he, h1, h2⟩, hb⟩
      cases b <;> simp only [g, Bool.false_eq_true, if_false, if_true, Prod.mk.injEq] at hb <;>
        obtain ⟨rfl, rfl⟩ := hb
      · exact ⟨⟨h2, h1⟩, e, he, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨⟨h1, h2⟩, e, he, Or.inl ⟨rfl, rfl⟩⟩
  rw [hset, Finset.card_image_of_injective _ hg, Finset.card_product]
  simp [eInF, A, mul_comm]

lemma isPF_iff (S : Set (Fin G.m)) :
    G.IsPseudoforest S ↔ ∀ s : Finset (Fin G.n), eInF G S ↑s ≤ s.card := by
  unfold Graph.IsPseudoforest MalleableSched.IsPseudoforestGraph
  constructor <;> intro h s <;> have := h s
  · rw [pairs_card] at this; omega
  · rw [pairs_card]; omega


lemma easy_bound {T : Set (Fin G.m)} (tail : Fin G.m → Fin G.n) (htail : G.IsOrientation tail)
    (k : ℕ) (hdeg : ∀ v, (Finset.univ.filter (fun e => e ∈ T ∧ tail e = v)).card ≤ k)
    (s : Finset (Fin G.n)) : eInF G T ↑s ≤ k * s.card := by
  unfold eInF
  rw [Finset.card_eq_sum_card_fiberwise (f := tail) (t := s)]
  · calc _ ≤ ∑ v ∈ s, k := Finset.sum_le_sum fun v _ => le_trans (Finset.card_le_card (by
            intro e he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
            exact ⟨he.1.1, he.2⟩)) (hdeg v)
      _ = k * s.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro e he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Finset.mem_coe] at he
    rcases htail e with h | h <;> rw [h]
    · exact he.2.1
    · exact he.2.2

lemma hall (k : ℕ) (h : ∀ s : Finset (Fin G.n), eInF G Set.univ ↑s ≤ k * s.card) :
    ∃ tail, G.IsKOut k tail := by
  let t : Fin G.m → Finset (Fin G.n × Fin k) := fun e =>
    ({(G.ends e).1, (G.ends e).2} : Finset (Fin G.n)) ×ˢ Finset.univ
  obtain ⟨f, hfinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 (by
    intro A
    set N := A.biUnion (fun e => ({(G.ends e).1, (G.ends e).2} : Finset (Fin G.n)))
    have hN : A.biUnion t = N ×ˢ Finset.univ := by
      ext ⟨v, j⟩; simp [t, N]
    rw [hN, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    calc A.card ≤ eInF G Set.univ ↑N := Finset.card_le_card (by
            intro e he
            simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_univ, true_and,
              Finset.mem_coe, N, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨⟨e, he, Or.inl rfl⟩, ⟨e, he, Or.inr rfl⟩⟩)
      _ ≤ k * N.card := h N
      _ = N.card * k := mul_comm _ _)
  refine ⟨fun e => (f e).1, ?_, ?_⟩
  · intro e
    have := hf e
    simp only [t, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_univ, and_true] at this
    exact this
  · intro v
    unfold Graph.outdegree
    calc _ ≤ (Finset.univ : Finset (Fin k)).card :=
          Finset.card_le_card_of_injOn (fun e => (f e).2) (by intro e _; simp) (by
            intro e he e' he' heq
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he he'
            exact hfinj (Prod.ext (he.trans he'.symm) heq))
      _ = k := by simp

lemma part1 (k : ℕ) : (∃ tail, G.IsKOut k tail) ↔
    ∃ c : Fin G.m → Fin k, G.PseudoforestPartition k c := by
  constructor
  · rintro ⟨tail, hor, hdeg⟩
    have hF : ∀ v, Nonempty ({e // e ∈ Finset.univ.filter (fun e => tail e = v)} ↪ Fin k) :=
      fun v => Function.Embedding.nonempty_of_card_le (by
        rw [Fintype.card_coe, Fintype.card_fin]; have := hdeg v; unfold Graph.outdegree at this
        convert this)
    let φ := fun v => (hF v).some
    let c : Fin G.m → Fin k := fun e => φ (tail e) ⟨e, by simp⟩
    have hc : ∀ v e (he : tail e = v), c e = φ v ⟨e, by simp [he]⟩ := by
      intro v e he; subst he; rfl
    refine ⟨c, fun i => ?_⟩
    rw [isPF_iff]
    intro s
    have := easy_bound (T := {e | c e = i}) tail hor 1 ?_ s
    · simpa using this
    · intro v
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      have h1 := hc v a ha.2
      have h2 := hc v b hb.2
      have := (φ v).injective (h1.symm.trans ((ha.1.trans hb.1.symm).trans h2))
      exact congrArg Subtype.val this
  · rintro ⟨c, hc⟩
    apply hall
    intro s
    calc eInF G Set.univ ↑s = ∑ i, eInF G {e | c e = i} ↑s := by
          unfold eInF
          rw [Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ) (by simp)]
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Set.mem_univ, Set.mem_ofPred_eq]; tauto
      _ ≤ ∑ _i : Fin k, s.card := Finset.sum_le_sum fun i _ => (isPF_iff _).1 (hc i) s
      _ = k * s.card := by simp

lemma eIn_eq (W : Finset (Fin G.n)) :
    TaitTobin.Outerplanar.eIn G.graph W = eInF G Set.univ ↑W := by
  unfold TaitTobin.Outerplanar.eIn eInF
  symm
  rw [← Finset.card_image_of_injective _ G.simple]
  congr 1
  ext z
  induction z using Sym2.ind with
  | h a b =>
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_univ,
      Finset.mem_coe, mem_edgeFinset, mem_edgeSet]
    constructor
    · rintro ⟨e, ⟨h1, h2⟩, he⟩
      have hadj : G.graph.Adj (G.ends e).1 (G.ends e).2 := ends_adj (G := G) (T := Set.univ) (Set.mem_univ e)
      rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨hadj, fun v hv => ?_⟩
        rcases Sym2.mem_iff.1 hv with rfl | rfl <;> assumption
      · refine ⟨hadj.symm, fun v hv => ?_⟩
        rcases Sym2.mem_iff.1 hv with rfl | rfl <;> assumption
    · rintro ⟨hadj, hW⟩
      change (G.onEdges Set.univ).Adj a b at hadj
      obtain ⟨e, -, h | h⟩ := onEdges_adj.1 hadj
      · refine ⟨e, ⟨h.1 ▸ hW _ (Sym2.mem_mk_left _ _), h.2 ▸ hW _ (Sym2.mem_mk_right _ _)⟩, ?_⟩
        rw [h.1, h.2]
      · refine ⟨e, ⟨h.1 ▸ hW _ (Sym2.mem_mk_right _ _), h.2 ▸ hW _ (Sym2.mem_mk_left _ _)⟩, ?_⟩
        rw [h.1, h.2]; exact Sym2.eq_swap

lemma rho_le_iff (k : ℕ) : G.rho ≤ k ↔ ∀ s : Finset (Fin G.n), eInF G Set.univ ↑s ≤ k * s.card := by
  unfold Graph.rho SparseDisc.pseudoarboricity
  rw [Finset.sup_le_iff]
  simp only [Finset.mem_univ, true_implies]
  refine forall_congr' fun W => ?_
  rw [eIn_eq]
  split_ifs with hW
  · have hc := hW.card_pos
    rw [Nat.div_le_iff_le_mul_add_pred hc, mul_comm k]
    generalize W.card * k = x
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.1 hW]
    simp [eInF]

lemma part2 : G.rho = G.minOutdegree := by
  have key : ∀ k, (∃ tail, G.IsKOut k tail) ↔ G.rho ≤ k := fun k =>
    ⟨fun ⟨t, ht⟩ => (rho_le_iff k).2 (fun s => easy_bound (T := Set.univ) t ht.1 k
      (fun v => by have := ht.2 v; unfold Graph.outdegree at this; simpa using this) s),
     fun h => hall k ((rho_le_iff k).1 h)⟩
  unfold Graph.minOutdegree
  apply le_antisymm
  · exact le_csInf ⟨G.rho, (key _).2 le_rfl⟩ fun k hk => (key k).1 hk
  · exact Nat.sInf_le ((key _).2 le_rfl)

end SolCA

theorem solution (G : ConstructiveArboricity.Exact.Graph) :
    (∀ k : ℕ, (∃ tail, G.IsKOut k tail) ↔
      ∃ c : Fin G.m → Fin k, G.PseudoforestPartition k c) ∧
    G.rho = G.minOutdegree :=
  ⟨SolCA.part1, SolCA.part2⟩
