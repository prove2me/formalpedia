-- Prove2me | solution 1 for MCPoise.lemma_2_10
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:35:10.783847+00:00
-- url     : https://prove2.me/submissions/728efd29-23fa-470d-9604-5afe6d83df08

import Mathlib
import Definitions.hex_58.hex_e1.Def_MCPoise_MultirootLP
import Definitions.hex_84.hex_12.Def_MCPoise_IsStage1

open MCPoise

theorem MCP_pos_card {α : Type*} [DecidableEq α] (l : List α) (e : α) :
    ((Finset.range l.length).filter fun i => l[i]? = some e).card = l.count e := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.length_append, List.length_singleton, Finset.range_add_one, Finset.filter_insert,
      List.count_append]
    have h1 : (Finset.range l.length).filter (fun i => (l ++ [a])[i]? = some e)
        = (Finset.range l.length).filter (fun i => l[i]? = some e) := by
      apply Finset.filter_congr
      intro i hi
      rw [Finset.mem_range] at hi
      rw [List.getElem?_append_left hi]
    rw [h1]
    by_cases h : a = e
    · subst h; simp [ih]
    · simp [h, ih]

theorem MCP_forall2_mem {α β : Type*} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) : ∀ b ∈ l2, ∃ a ∈ l1, R a b := by
  induction h with
  | nil => intro b hb; simp at hb
  | cons hab _ ih =>
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, by simp, hab⟩
    · obtain ⟨a, ha, hr⟩ := ih b hb
      exact ⟨a, by simp [ha], hr⟩

theorem MCP_pEdges_eq {V : Type*} (l : List V) :
    pEdges l = (l.zip l.tail).map (fun uv => s(uv.1, uv.2)) := by
  simp [pEdges, List.zip_eq_zipWith, List.map_zipWith]

section
variable {V : Type*} [DecidableEq V]

theorem MCP_exists_pos (M : MGraph V) (p : MPath V) (hp : IsMPath M p) (e : Sym2 V)
    (he : e ∈ pEdges p.vs) : ∃ i ∈ p.es, M.edges[i]? = some e := by
  rw [MCP_pEdges_eq, List.mem_map] at he
  obtain ⟨uv, huv, rfl⟩ := he
  exact MCP_forall2_mem hp.2 uv huv

theorem MCP_count_le (M : MGraph V) (Q : List (MPath V))
    (hQ : ∀ p ∈ Q, IsMPath M p) (hpw : Q.Pairwise fun p p' => ∀ e ∈ p.es, e ∉ p'.es)
    (e : Sym2 V) :
    (Finset.univ.filter fun q : Fin Q.length => e ∈ pEdges Q[q].vs).card ≤ M.edges.count e := by
  classical
  rw [← MCP_pos_card]
  have hex : ∀ q : Fin Q.length, e ∈ pEdges Q[q].vs → ∃ i ∈ Q[q].es, M.edges[i]? = some e :=
    fun q hq => MCP_exists_pos M Q[q] (hQ _ (List.getElem_mem _)) e hq
  let g : Fin Q.length → ℕ := fun q =>
    if h : e ∈ pEdges Q[q].vs then Classical.choose (hex q h) else 0
  have hg : ∀ q : Fin Q.length, ∀ h : e ∈ pEdges Q[q].vs,
      g q ∈ Q[q].es ∧ M.edges[g q]? = some e := by
    intro q h
    have := Classical.choose_spec (hex q h)
    simp only [g, dif_pos h]
    exact this
  apply Finset.card_le_card_of_injOn g
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq
    have h2 := (hg q hq).2
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    refine ⟨?_, h2⟩
    by_contra hlt
    rw [List.getElem?_eq_none (not_lt.1 hlt)] at h2
    exact absurd h2 (by simp)
  · intro q hq q' hq' hqq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq hq'
    by_contra hne
    have h1 := (hg q hq).1
    have h2 := (hg q' hq').1
    rw [hqq] at h1
    rw [List.pairwise_iff_getElem] at hpw
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · exact hpw q.1 q'.1 q.2 q'.2 hlt _ h1 h2
    · exact hpw q'.1 q.1 q'.2 q.2 hlt _ h2 h1

theorem MCP_ends_le (S : Finset V) (l : List V) :
    (S.filter fun t => l.head? = some t ∨ l.getLast? = some t).card ≤ 2 := by
  calc (S.filter fun t => l.head? = some t ∨ l.getLast? = some t).card
      ≤ (l.head?.toFinset ∪ l.getLast?.toFinset).card := by
        apply Finset.card_le_card
        intro t ht
        simp only [Finset.mem_filter] at ht
        simp only [Finset.mem_union, Option.mem_toFinset, Option.mem_def]
        exact ht.2
    _ ≤ l.head?.toFinset.card + l.getLast?.toFinset.card := Finset.card_union_le _ _
    _ ≤ 1 + 1 := by
        apply Nat.add_le_add
        · rw [Option.card_toFinset]; cases l.head? <;> simp
        · rw [Option.card_toFinset]; cases l.getLast? <;> simp
    _ = 2 := rfl

theorem MCP_pEdges_mem {W : Type*} (l : List W) : ∀ a b, s(a, b) ∈ pEdges l → a ∈ l ∧ b ∈ l := by
  intro a b h
  rw [MCP_pEdges_eq, List.mem_map] at h
  obtain ⟨uv, huv, he⟩ := h
  have h1 := (List.of_mem_zip huv).1
  have h2 := List.mem_of_mem_tail (List.of_mem_zip huv).2
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨h1, h2⟩
  · exact ⟨h2, h1⟩

theorem MCP_pEdges_nodup {W : Type*} (l : List W) (h : l.Nodup) : (pEdges l).Nodup := by
  induction l with
  | nil => simp [pEdges]
  | cons x rest ih =>
    cases rest with
    | nil => simp [pEdges]
    | cons y rest =>
      have : pEdges (x :: y :: rest) = s(x, y) :: pEdges (y :: rest) := by simp [pEdges]
      rw [this, List.nodup_cons]
      rw [List.nodup_cons] at h
      exact ⟨fun hm => h.1 (MCP_pEdges_mem _ x y hm).1, ih h.2⟩

theorem MCP_fin_filter_card {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter fun q : Fin l.length => P l[q]).card = (l.filter P).length := by
  rw [Finset.card_filter]
  have := Fin.sum_univ_fun_getElem l (fun x => if P x then 1 else 0)
  simp only [Fin.getElem_fin]
  rw [this, ← List.countP_eq_length_filter]
  clear this
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
    by_cases h : P a <;> simp [h, add_comm]

theorem MCP_pathSet_finite [Fintype V] (G : SimpleGraph V) (a b : V) (d : ℕ) :
    (pathSet G a b d).Finite := by
  have h : ({l : List V | l.Nodup}).Finite := by
    have : Finite {l : List V // l.Nodup} := inferInstance
    exact Set.finite_coe_iff.1 this
  exact h.subset (fun p hp => hp.1.1)

theorem MCP_load_nonneg (P : Set (List V)) (f : List V → ℝ) (hf : ∀ p ∈ P, 0 ≤ f p)
    (e : Sym2 V) : 0 ≤ pathLoad P f e := by
  unfold pathLoad
  exact finsum_nonneg (fun p => finsum_nonneg (fun hp => hf p hp.1))

theorem MCP_load_sum [Fintype V] (G : SimpleGraph V) (a b : V) (d : ℕ) (f : List V → ℝ)
    (hf : ∀ p ∈ pathSet G a b d, 0 ≤ f p) (hu : ∑ᶠ p ∈ pathSet G a b d, f p = 1) :
    ∑ e : Sym2 V, pathLoad (pathSet G a b d) f e ≤ d := by
  classical
  have hfin := MCP_pathSet_finite G a b d
  set PF := hfin.toFinset with hPF
  have hmem : ∀ p, p ∈ PF ↔ p ∈ pathSet G a b d := fun p => by simp [hPF]
  have h1 : ∀ e : Sym2 V, pathLoad (pathSet G a b d) f e
      = ∑ p ∈ PF, if e ∈ pEdges p then f p else 0 := by
    intro e
    unfold pathLoad
    have : {p ∈ pathSet G a b d | e ∈ pEdges p} = ↑(PF.filter fun p => e ∈ pEdges p) := by
      ext p; simp [hmem]
    rw [this, finsum_mem_coe_finset, Finset.sum_filter]
  have h2 : ∑ p ∈ PF, f p = 1 := by
    rw [← hu]
    have : pathSet G a b d = ↑PF := by ext p; simp [hmem]
    rw [this, finsum_mem_coe_finset]
  simp_rw [h1]
  rw [Finset.sum_comm]
  calc ∑ p ∈ PF, ∑ e : Sym2 V, (if e ∈ pEdges p then f p else 0)
      = ∑ p ∈ PF, f p * ((pEdges p).toFinset.card : ℝ) := by
        apply Finset.sum_congr rfl
        intro p _
        have hs : (Finset.univ.filter fun e : Sym2 V => e ∈ pEdges p) = (pEdges p).toFinset := by
          ext e; simp
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, hs]
    _ ≤ ∑ p ∈ PF, f p * (d : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp' := (hmem p).1 hp
        apply mul_le_mul_of_nonneg_left _ (hf p hp')
        have := (List.toFinset_card_le (pEdges p)).trans hp'.2
        exact_mod_cast this
    _ = d := by rw [← Finset.sum_mul, h2, one_mul]

end

theorem MCP_double {V : Type*} [DecidableEq V] (S : Finset V) (Q : List (MPath V))
    (Qt : V → Finset (Fin Q.length))
    (hend : ∀ t ∈ S, ∀ q ∈ Qt t, Q[q].vs.head? = some t ∨ Q[q].vs.getLast? = some t)
    (P : Fin Q.length → Prop) [DecidablePred P] :
    ∑ t ∈ S, ((Qt t).filter P).card ≤ 2 * (Finset.univ.filter P).card := by
  classical
  calc ∑ t ∈ S, ((Qt t).filter P).card
      ≤ ∑ t ∈ S, ∑ q ∈ Finset.univ.filter P,
          (if Q[q].vs.head? = some t ∨ Q[q].vs.getLast? = some t then 1 else 0) := by
        apply Finset.sum_le_sum
        intro t ht
        rw [← Finset.card_filter]
        apply Finset.card_le_card
        intro q hq
        rw [Finset.mem_filter] at hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hq.2, hend t ht q hq.1⟩
    _ = ∑ q ∈ Finset.univ.filter P,
          (S.filter fun t => Q[q].vs.head? = some t ∨ Q[q].vs.getLast? = some t).card := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro q _
        rw [← Finset.card_filter]
    _ ≤ ∑ q ∈ Finset.univ.filter P, 2 := by
        apply Finset.sum_le_sum
        intro q _
        exact MCP_ends_le S _
    _ = 2 * (Finset.univ.filter P).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem MCP_210_one {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : V)
    (S : Finset V) (Lp : ℕ) (f : V → List V → ℝ) (xh : Sym2 V → ℝ) (C : ℕ) (M : MGraph V)
    (Q : List (MPath V)) (Qt : V → Finset (Fin Q.length))
    (hs : IsStage1 G r S Lp f xh C M Q Qt) (e : Sym2 V) (he : e ∈ G.edgeSet)
    (P : Fin Q.length → Prop) [DecidablePred P] (hP : ∀ q, P q ↔ e ∈ pEdges Q[q].vs) :
    ∑ t ∈ Sprime S Lp C Q Qt, ∑ q ∈ surv Lp Q Qt t,
        (if P q then yWeight Lp Q Qt t else 0) ≤ 8 * xh e := by
  classical
  have hC : (0 : ℝ) < C := by exact_mod_cast hs.C_pos
  have hA : ((Finset.univ.filter P).card : ℝ) ≤ C * xh e := by
    rw [← (hs.copies e).1 he]
    have h := MCP_count_le M Q (fun p hp => (hs.packing.1 p hp).1) hs.packing.2 e
    have h2 : (Finset.univ.filter P) = Finset.univ.filter fun q : Fin Q.length => e ∈ pEdges Q[q].vs := by
      apply Finset.filter_congr; intro q _; exact hP q
    rw [h2]
    exact_mod_cast h
  have hd := MCP_double S Q Qt hs.sel_end P
  have hsub : Sprime S Lp C Q Qt ⊆ S := Finset.filter_subset _ _
  calc ∑ t ∈ Sprime S Lp C Q Qt, ∑ q ∈ surv Lp Q Qt t, (if P q then yWeight Lp Q Qt t else 0)
      ≤ ∑ t ∈ Sprime S Lp C Q Qt, (4 / (C : ℝ)) * (((Qt t).filter P).card : ℝ) := by
        apply Finset.sum_le_sum
        intro t ht
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        have ht' : C ≤ 4 * (surv Lp Q Qt t).card := (Finset.mem_filter.1 ht).2
        have hpos : 0 < (surv Lp Q Qt t).card := by have := hs.C_pos; omega
        have hposR : (0 : ℝ) < (surv Lp Q Qt t).card := by exact_mod_cast hpos
        have hy : yWeight Lp Q Qt t ≤ 4 / (C : ℝ) := by
          unfold yWeight
          rw [div_le_div_iff₀ hposR hC]
          have : (C : ℝ) ≤ 4 * ((surv Lp Q Qt t).card : ℝ) := by exact_mod_cast ht'
          linarith
        have hcard : (((surv Lp Q Qt t).filter P).card : ℝ) ≤ (((Qt t).filter P).card : ℝ) := by
          have : (surv Lp Q Qt t).filter P ⊆ (Qt t).filter P :=
            Finset.filter_subset_filter _ (Finset.filter_subset _ _)
          exact_mod_cast Finset.card_le_card this
        have hy0 : (0 : ℝ) ≤ yWeight Lp Q Qt t := by unfold yWeight; positivity
        exact mul_le_mul hy hcard (by positivity) (by positivity)
    _ ≤ ∑ t ∈ S, (4 / (C : ℝ)) * (((Qt t).filter P).card : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro t _ _
        positivity
    _ = (4 / (C : ℝ)) * ((∑ t ∈ S, ((Qt t).filter P).card : ℕ) : ℝ) := by
        rw [← Finset.mul_sum]; push_cast; rfl
    _ ≤ (4 / (C : ℝ)) * ((2 * (Finset.univ.filter P).card : ℕ) : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast hd
    _ ≤ (4 / (C : ℝ)) * (2 * (C * xh e)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        push_cast
        linarith
    _ = 8 * xh e := by field_simp; ring

open scoped Classical in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {μ : ℕ} (r : Fin μ → V)
    (S : Fin μ → Finset V) (LΔ : ℝ) (Lp : ℕ) (x : Sym2 V → Fin μ → ℝ) (f : Fin μ → V → List V → ℝ)
    (hLP : MultirootLP G r S LΔ Lp x f) (C : Fin μ → ℕ) (M : Fin μ → MGraph V)
    (Q : Fin μ → List (MPath V)) (Qt : ∀ j, V → Finset (Fin (Q j).length))
    (hst : ∀ j, (S j).Nonempty →
      IsStage1 G (r j) (S j) Lp (f j) (fun e => x e j) (C j) (M j) (Q j) (Qt j)) :
    (∀ j, ∀ e ∈ G.edgeSet,
      ∑ t ∈ Sprime (S j) Lp (C j) (Q j) (Qt j), ∑ q ∈ surv Lp (Q j) (Qt j) t,
        (if e ∈ pEdges (Q j)[q].vs then yWeight Lp (Q j) (Qt j) t else 0) ≤ 8 * x e j) ∧
    ∀ v, ∑ e ∈ delta G v, ∑ j, ∑ t ∈ Sprime (S j) Lp (C j) (Q j) (Qt j),
      ∑ q ∈ surv Lp (Q j) (Qt j) t,
        (if e ∈ pEdges (Q j)[q].vs then yWeight Lp (Q j) (Qt j) t else 0) ≤ 8 * LΔ := by
  have h1 : ∀ j, ∀ e ∈ G.edgeSet,
      ∑ t ∈ Sprime (S j) Lp (C j) (Q j) (Qt j), ∑ q ∈ surv Lp (Q j) (Qt j) t,
        (if e ∈ pEdges (Q j)[q].vs then yWeight Lp (Q j) (Qt j) t else 0) ≤ 8 * x e j := by
    intro j e he
    by_cases hne : (S j).Nonempty
    · exact MCP_210_one G (r j) (S j) Lp (f j) (fun e => x e j) (C j) (M j) (Q j) (Qt j)
        (hst j hne) e he (fun q => e ∈ pEdges (Q j)[q].vs) (fun q => Iff.rfl)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have : Sprime (S j) Lp (C j) (Q j) (Qt j) = ∅ := by simp [Sprime, hne]
      rw [this, Finset.sum_empty]
      have := (hLP.x_mem e he j).1
      linarith
  refine ⟨h1, ?_⟩
  intro v
  calc _ ≤ ∑ e ∈ delta G v, ∑ j, 8 * x e j := by
        apply Finset.sum_le_sum
        intro e he
        apply Finset.sum_le_sum
        intro j _
        apply h1 j e
        unfold delta at he
        exact (Finset.mem_filter.1 he).2.1
    _ = 8 * ∑ e ∈ delta G v, ∑ j, x e j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        rw [Finset.mul_sum]
    _ ≤ 8 * LΔ := by
        have := hLP.degree v
        linarith
