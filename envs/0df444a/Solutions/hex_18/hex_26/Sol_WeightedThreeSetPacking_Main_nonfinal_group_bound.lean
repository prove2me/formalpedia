-- Prove2me | solution 1 for WeightedThreeSetPacking.Main.nonfinal_group_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:44:08.63957+00:00
-- url     : https://prove2.me/submissions/620cd829-7fda-46d2-9820-f53626860070

import Definitions.hex_37.hex_82.Def_WeightedThreeSetPacking_Main_Analysis
import Theorems.hex_f3.hex_f4.Thm_WeightedThreeSetPacking_Main_table_2_thiery_coefficients
import Theorems.hex_53.hex_c0.Thm_WeightedThreeSetPacking_Main_tree_slack_layer_cake
import Definitions.hex_8b.hex_28.Def_WeightedThreeSetPacking_Main_NonfinalGroup

open WeightedThreeSetPacking.Main
open scoped BigOperators
open Classical

namespace L46Aux
variable {V : Type} [Fintype V] [DecidableEq V]

theorem remaining_succ_subset (D : Analysis V) (i : ℕ) :
    remaining D (i+1) ⊆ remaining D i := by
  intro x hx
  simp only [remaining, Finset.mem_filter] at hx
  exact hx.1

theorem remaining_subset_A (D : Analysis V) : ∀ i, remaining D i ⊆ D.A
  | 0 => by simp [remaining]
  | i+1 => (remaining_succ_subset D i).trans (remaining_subset_A D i)

theorem linked_mono (D : Analysis V) (i : ℕ) {I J : Finset V} (h : I ⊆ J) {u w : V}
    (hl : linked D i I u w) : linked D i J u w :=
  ⟨h hl.1, h hl.2.1, hl.2.2⟩

theorem linked_symm (D : Analysis V) (i : ℕ) (I : Finset V) {u w : V}
    (h : linked D i I u w) : linked D i I w u := by
  obtain ⟨hu, hw, e, he, hl, h⟩ := h
  exact ⟨hw, hu, e, he, hl, h.symm⟩

theorem rtg_linked_symm (D : Analysis V) (i : ℕ) (I : Finset V) {u w : V}
    (h : Relation.ReflTransGen (linked D i I) u w) :
    Relation.ReflTransGen (linked D i I) w u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (linked_symm D i I hbc) ih

theorem rtg_linked_mono (D : Analysis V) (i : ℕ) {I J : Finset V} (h : I ⊆ J) {u w : V}
    (hr : Relation.ReflTransGen (linked D i I) u w) :
    Relation.ReflTransGen (linked D i J) u w := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (linked_mono D i h hbc)

theorem component_mono (D : Analysis V) (i : ℕ) {I J : Finset V} (h : I ⊆ J) (v : V) :
    component D i I v ⊆ component D i J v := by
  intro u hu
  simp only [component, Finset.mem_filter] at hu ⊢
  exact ⟨h hu.1, rtg_linked_mono D i h hu.2⟩

theorem component_eq_of_reach (D : Analysis V) (i : ℕ) (I : Finset V) {v w : V}
    (h : Relation.ReflTransGen (linked D i I) v w) :
    component D i I w = component D i I v := by
  ext u
  simp only [component, Finset.mem_filter]
  constructor
  · rintro ⟨hu, h2⟩; exact ⟨hu, h.trans h2⟩
  · rintro ⟨hu, h2⟩; exact ⟨hu, (rtg_linked_symm D i I h).trans h2⟩

theorem remaining_three_eq (D : Analysis V) :
    remaining D 3 = (remaining D 2).filter (fun v =>
      (component D 3 (remaining D 2) v).card < D.cutoff ∧
      (2 = 0 ∨ component D 3 (remaining D 2) v = component D 3 D.A v)) := rfl

theorem mem_remaining_three (D : Analysis V) {v : V} (hv : v ∈ remaining D 3) :
    v ∈ remaining D 2 ∧ (component D 3 (remaining D 2) v).card < D.cutoff ∧
      component D 3 (remaining D 2) v = component D 3 D.A v := by
  rw [remaining_three_eq, Finset.mem_filter] at hv
  exact ⟨hv.1, hv.2.1, hv.2.2.resolve_left (by norm_num)⟩

/-- For a vertex of `remaining D 3`, its layer-3 component inside `remaining D 3`
equals its layer-3 component in all of `A`. -/
theorem component_three_eq (D : Analysis V) {v : V} (hv : v ∈ remaining D 3) :
    component D 3 (remaining D 3) v = component D 3 D.A v := by
  obtain ⟨hv2, hcard, hcomp⟩ := mem_remaining_three D hv
  have hR2A := remaining_subset_A D 2
  have key : ∀ w, Relation.ReflTransGen (linked D 3 (remaining D 2)) v w →
      w ∈ remaining D 3 ∧ Relation.ReflTransGen (linked D 3 (remaining D 3)) v w := by
    intro w hw
    induction hw with
    | refl => exact ⟨hv, Relation.ReflTransGen.refl⟩
    | @tail b c hvb hbc ih =>
      have hc2 : c ∈ remaining D 2 := hbc.2.1
      have hreach : Relation.ReflTransGen (linked D 3 (remaining D 2)) v c := hvb.tail hbc
      have e1 := component_eq_of_reach D 3 _ hreach
      have e2 := component_eq_of_reach D 3 D.A
        (rtg_linked_mono D 3 hR2A hreach)
      have hc3 : c ∈ remaining D 3 := by
        rw [remaining_three_eq, Finset.mem_filter]
        refine ⟨hc2, by rw [e1]; exact hcard, Or.inr (by rw [e1, e2]; exact hcomp)⟩
      exact ⟨hc3, ih.2.tail ⟨ih.1, hc3, hbc.2.2⟩⟩
  apply Finset.Subset.antisymm
  · exact component_mono D 3 (remaining_subset_A D 3) v
  · rw [← hcomp]
    intro u hu
    simp only [component, Finset.mem_filter] at hu ⊢
    exact key u hu.2

theorem finalComponent_spec (D : Analysis V) {T : Finset V} (hT : FinalComponent D T) :
    ∃ v ∈ remaining D 3, T = component D 3 D.A v ∧ T ⊆ D.A ∧ T.card < D.cutoff := by
  obtain ⟨v, hv, rfl⟩ := hT
  obtain ⟨-, hcard, hcomp⟩ := mem_remaining_three D hv
  refine ⟨v, hv, component_three_eq D hv, ?_, ?_⟩
  · intro u hu; exact remaining_subset_A D 3 (Finset.mem_filter.1 hu).1
  · rw [component_three_eq D hv, ← hcomp]; exact hcard

theorem mem_neighbors (D : Analysis V) (X Y : Finset V) (y : V) :
    y ∈ neighbors D X Y ↔ y ∈ Y ∧ (y ∈ X ∨ ∃ x ∈ X, D.graph.Adj x y) := by
  simp [neighbors]

theorem mem_claw (D : Analysis V) (u o : V) :
    o ∈ claw D u ↔ o ∈ D.O ∧ D.center o = u := by
  simp [claw]

/-- Claw members are the center or adjacent to it. -/
theorem claw_adj (D : Analysis V) (hvalid : ValidAnalysis D) {u o : V}
    (ho : o ∈ claw D u) : u ∈ D.A ∧ (o = u ∨ D.graph.Adj o u) := by
  rw [mem_claw] at ho
  have h := (hvalid.2.2.2.2.2 o ho.1).1
  rw [ho.2, mem_neighbors] at h
  rcases h with ⟨hu, h | ⟨x, hx, hadj⟩⟩
  · exact ⟨hu, Or.inl (Finset.mem_singleton.1 h).symm⟩
  · rw [Finset.mem_singleton] at hx; subst hx; exact ⟨hu, Or.inr hadj⟩

theorem claw_common (D : Analysis V) (hvalid : ValidAnalysis D) {u o : V}
    (ho : o ∈ claw D u) (hoA : o ∈ D.A) : o = u := by
  obtain ⟨huA, h | h⟩ := claw_adj D hvalid ho
  · exact h
  · exact absurd h (hvalid.2.1 o hoA u huA (D.graph.ne_of_adj h))

theorem claw_card (D : Analysis V) (hvalid : ValidAnalysis D) {u : V} (hu : u ∈ D.A) :
    (claw D u).card ≤ 3 := by
  refine le_trans (Finset.card_le_card ?_) (hvalid.2.2.2.2.1 u hu)
  intro o ho
  have hoO := ((mem_claw D u o).1 ho).1
  rw [mem_neighbors]
  rcases (claw_adj D hvalid ho).2 with h | h
  · exact ⟨hoO, Or.inl (by simp [h])⟩
  · exact ⟨hoO, Or.inr ⟨u, by simp, h.symm⟩⟩

theorem s0_ge : (18 : ℕ) ≤ 3 * s₀ := by
  norm_num [s₀, layerExchangeRadius, Finset.sum_range_succ]

theorem sqm_nonneg_mono (D : Analysis V) {X Y : Finset V} (h : X ⊆ Y) :
    squareMass D X ≤ squareMass D Y :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)

end L46Aux

namespace L42Aux

open Classical

/-- Two distinct paths with the same endpoints yield a cycle of length at most
the sum of their lengths. -/
theorem egirth_le_of_two_paths {V : Type} {G : SimpleGraph V} {x y : V}
    (p q : G.Walk x y) (hp : p.IsPath) (hq : q.IsPath) (hne : p ≠ q) :
    G.egirth ≤ ((p.length + q.length : ℕ) : ℕ∞) := by
  let s : Set (Sym2 V) := {e | e ∈ p.edges ∨ e ∈ q.edges}
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet s
  have hHG : H ≤ G := by
    intro a b hab
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    rcases hab.1 with h | h
    · exact p.adj_of_mem_edges h
    · exact q.adj_of_mem_edges h
  have hpH : ∀ e, e ∈ p.edges → e ∈ H.edgeSet := by
    intro e he
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨Or.inl he, G.not_isDiag_of_mem_edgeSet (p.edges_subset_edgeSet he)⟩
  have hqH : ∀ e, e ∈ q.edges → e ∈ H.edgeSet := by
    intro e he
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨Or.inr he, G.not_isDiag_of_mem_edgeSet (q.edges_subset_edgeSet he)⟩
  have hnotacyc : ¬ H.IsAcyclic := by
    intro hac
    have := SimpleGraph.IsAcyclic.path_unique hac ⟨p.transfer H hpH, hp.transfer hpH⟩ ⟨q.transfer H hqH, hq.transfer hqH⟩
    have h2 : p.transfer H hpH = q.transfer H hqH := congrArg Subtype.val this
    apply hne
    have h3 := congrArg (fun w => w.transfer G (fun e he =>
      SimpleGraph.edgeSet_mono hHG (w.edges_subset_edgeSet he))) h2
    simpa [SimpleGraph.Walk.transfer_transfer, SimpleGraph.Walk.transfer_self] using h3
  simp only [SimpleGraph.IsAcyclic, not_forall, not_not] at hnotacyc
  obtain ⟨a, c, hc⟩ := hnotacyc
  have hcG := hc.mapLe hHG
  refine le_trans (SimpleGraph.egirth_le_length hcG) ?_
  have hlen : (c.mapLe hHG).length = c.length := by simp
  rw [hlen]
  have hnd : c.edges.Nodup := hc.edges_nodup
  have hsub : c.edges.toFinset ⊆ p.edges.toFinset ∪ q.edges.toFinset := by
    intro e he
    rw [List.mem_toFinset] at he
    have := c.edges_subset_edgeSet he
    rw [SimpleGraph.edgeSet_fromEdgeSet] at this
    rcases this.1 with h | h
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr h)
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr h)
  have h1 := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd] at h1
  have h2 := Finset.card_union_le p.edges.toFinset q.edges.toFinset
  have h3 := List.toFinset_card_le p.edges
  have h4 := List.toFinset_card_le q.edges
  rw [SimpleGraph.Walk.length_edges] at h1 h3 h4
  exact_mod_cast (by omega : c.length ≤ p.length + q.length)


variable {V : Type} [Fintype V] [DecidableEq V]
end L42Aux

namespace L32Alg

/-- Layer-cake form of Thiery's tree-slack lemma (Lemma 2.4.5), for an arbitrary finite
set `T`: if every subset `U ⊆ T` has nonnegative joint slack
`Σ_{v∈U} d v - Σ_{h∈U} Σ_{t ∈ B h ∩ U} w t²`, and blockers are no heavier than their
heads, then the weighted sum `Σ_v d v / w v` dominates `Σ_h w²(B h ∩ T)/w h`. -/
theorem layer_cake {V : Type} [DecidableEq V] (T : Finset V) (w d : V → ℝ) (B : V → Finset V)
    (hw : ∀ v ∈ T, 0 < w v) (hB : ∀ h ∈ T, ∀ t ∈ B h, t ∈ T → w t ≤ w h)
    (hG : ∀ U ⊆ T, 0 ≤ ∑ v ∈ U, (d v - ∑ t ∈ (B v).filter (· ∈ U), w t ^ 2)) :
    0 ≤ ∑ v ∈ T, (d v - ∑ t ∈ (B v).filter (· ∈ T), w t ^ 2) / w v := by
  -- claim: for all U ⊆ T and λ ≥ max_U w, G(U)/λ ≤ φ(U)
  have claim : ∀ n, ∀ U ⊆ T, U.card = n → ∀ lam : ℝ, 0 < lam → (∀ v ∈ U, w v ≤ lam) →
      (∑ v ∈ U, (d v - ∑ t ∈ (B v).filter (· ∈ U), w t ^ 2)) / lam ≤
        ∑ v ∈ U, (d v - ∑ t ∈ (B v).filter (· ∈ U), w t ^ 2) / w v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro U hUT hn lam hlam hle
    rcases U.eq_empty_or_nonempty with hU | hU
    · subst hU; simp
    obtain ⟨vM, hvMU, hvM⟩ := Finset.exists_mem_eq_sup' hU w
    have hleM : ∀ v ∈ U, w v ≤ w vM := fun v hv => hvM ▸ Finset.le_sup' w hv
    set M := w vM with hM
    have hMpos : 0 < M := hw vM (hUT hvMU)
    set U' := U.filter (fun v => w v < M) with hU'
    have hU'U : U' ⊆ U := Finset.filter_subset _ _
    have hcard : U'.card < n := by
      rw [← hn]
      refine Finset.card_lt_card ⟨hU'U, fun h => ?_⟩
      have := h hvMU
      simp [hU'] at this
      exact lt_irrefl _ this.2
    -- for heads in U', blockers in U lie in U'
    have hfilt : ∀ v ∈ U', (B v).filter (· ∈ U) = (B v).filter (· ∈ U') := by
      intro v hv
      have hv' := Finset.mem_filter.1 hv
      ext t
      simp only [Finset.mem_filter, hU']
      constructor
      · rintro ⟨htB, htU⟩
        exact ⟨htB, htU, lt_of_le_of_lt (hB v (hUT hv'.1) t htB (hUT htU)) hv'.2⟩
      · rintro ⟨htB, htU, -⟩; exact ⟨htB, htU⟩
    set f : V → ℝ := fun v => d v - ∑ t ∈ (B v).filter (· ∈ U), w t ^ 2 with hf
    set f' : V → ℝ := fun v => d v - ∑ t ∈ (B v).filter (· ∈ U'), w t ^ 2 with hf'
    have hff' : ∀ v ∈ U', f v = f' v := by intro v hv; simp only [hf, hf', hfilt v hv]
    have IH := ih U'.card hcard U' (hU'U.trans hUT) rfl M hMpos
      (fun v hv => (Finset.mem_filter.1 hv).2.le)
    -- split U into U' and the top level
    have hsplit1 : ∑ v ∈ U, f v = ∑ v ∈ U', f' v + ∑ v ∈ U.filter (fun v => ¬ w v < M), f v := by
      rw [← Finset.sum_filter_add_sum_filter_not U (fun v => w v < M)]
      congr 1
      exact Finset.sum_congr rfl hff'
    have hsplit2 : ∑ v ∈ U, f v / w v =
        ∑ v ∈ U', f' v / w v + ∑ v ∈ U.filter (fun v => ¬ w v < M), f v / M := by
      rw [← Finset.sum_filter_add_sum_filter_not U (fun v => w v < M)]
      congr 1
      · exact Finset.sum_congr rfl (fun v hv => by rw [hff' v hv])
      · refine Finset.sum_congr rfl (fun v hv => ?_)
        have hv' := Finset.mem_filter.1 hv
        rw [le_antisymm (hleM v hv'.1) (not_lt.1 hv'.2)]
    have hGU : 0 ≤ ∑ v ∈ U, f v := hG U hUT
    have htop : ∑ v ∈ U.filter (fun v => ¬ w v < M), f v / M =
        (∑ v ∈ U.filter (fun v => ¬ w v < M), f v) / M := by rw [Finset.sum_div]
    have hlamM : M ≤ lam := hle vM hvMU
    have h1 : (∑ v ∈ U, f v) / lam ≤ (∑ v ∈ U, f v) / M :=
      div_le_div_of_nonneg_left hGU hMpos hlamM
    have h2 : (∑ v ∈ U, f v) / M = (∑ v ∈ U', f' v) / M +
        (∑ v ∈ U.filter (fun v => ¬ w v < M), f v) / M := by rw [hsplit1, add_div]
    show (∑ v ∈ U, f v) / lam ≤ ∑ v ∈ U, f v / w v
    rw [hsplit2, htop]
    linarith
  rcases T.eq_empty_or_nonempty with hT | hT
  · subst hT; simp
  obtain ⟨vM, hvMT, hvM⟩ := Finset.exists_mem_eq_sup' hT w
  have hMpos : 0 < T.sup' hT w := by rw [hvM]; exact hw vM hvMT
  have := claim T.card T le_rfl rfl (T.sup' hT w) hMpos (fun v hv => Finset.le_sup' w hv)
  have h0 := div_nonneg (hG T le_rfl) hMpos.le
  linarith

theorem sum_biUnion_le_on {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (f : ι → ℝ)
    (C : Finset κ) (t : κ → Finset ι) (hf : ∀ o ∈ C, ∀ x ∈ t o, 0 ≤ f x) :
    ∑ x ∈ C.biUnion t, f x ≤ ∑ o ∈ C, ∑ x ∈ t o, f x := by
  induction C using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have ih' := ih (fun o ho => hf o (Finset.mem_insert_of_mem ho))
    have hu : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := by
      rw [← Finset.sum_union_inter]
      have : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x :=
        Finset.sum_nonneg (fun x hx => hf a (Finset.mem_insert_self a s) x (Finset.mem_inter.1 hx).1)
      linarith
    linarith

/-- Per-vertex algebra for the final-root slack bound. -/
theorem vertex_bound {V : Type} [DecidableEq V] (w : V → ℝ) (v : V) (C : Finset V)
    (N : V → Finset V) (T : Finset V) (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hv : 0 < w v)
    (hout : ∀ o ∈ C, ∀ u ∈ N o, u ∉ T → w u ≤ κ ^ 2 * w v)
    (hpos : ∀ o ∈ C, ∀ u ∈ N o, 0 ≤ w u)
    (hdisj : ∀ o ∈ C, ∀ o' ∈ C, o ≠ o' → ∀ u ∈ N o, u ∈ T → u ∉ N o')
    (Δ Ψ Q A : ℝ)
    (hΔ : Δ = w v ^ 2 + ∑ u ∈ C.biUnion N, w u ^ 2 - ∑ o ∈ C, w o ^ 2)
    (hΨ : Ψ = ∑ o ∈ C, ((w o - w v) ^ 2 + w v * ∑ u ∈ N o, w u - ∑ u ∈ N o, w u ^ 2))
    (hQ : Q ≤ (1 - κ) * ∑ o ∈ C, (w v + ∑ u ∈ N o, w u))
    (hA : A = ∑ o ∈ C, ∑ u ∈ (N o).filter (· ∈ T), w u) :
    (1 / κ) * (w v - (∑ o ∈ C, w o ^ 2) / w v +
        (∑ u ∈ (C.biUnion N).filter (· ∉ T), w u ^ 2) / w v) ≤
      (Δ + Ψ) / w v - Q + ((1 - κ) / κ) * w v - κ * A := by
  set W := w v with hW
  set B := C.biUnion N with hBdef
  -- split sums over each N o into the parts inside and outside T
  have splitN : ∀ (g : V → ℝ) (o : V), ∑ u ∈ N o, g u =
      ∑ u ∈ (N o).filter (· ∈ T), g u + ∑ u ∈ (N o).filter (· ∉ T), g u :=
    fun g o => (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have splitB : ∑ u ∈ B, w u ^ 2 =
      ∑ u ∈ B.filter (· ∈ T), w u ^ 2 + ∑ u ∈ B.filter (· ∉ T), w u ^ 2 :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  -- inside T: disjoint union
  have hBin : B.filter (· ∈ T) = C.biUnion (fun o => (N o).filter (· ∈ T)) := by
    ext u; simp [hBdef, Finset.mem_biUnion, Finset.mem_filter]; tauto
  have hpd : (C : Set V).PairwiseDisjoint (fun o => (N o).filter (· ∈ T)) := by
    intro o ho o' ho' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu hu'
    rw [Finset.mem_filter] at hu hu'
    exact hdisj o ho o' ho' hne u hu.1 hu.2 hu'.1
  have hin2 : ∑ o ∈ C, ∑ u ∈ (N o).filter (· ∈ T), w u ^ 2 = ∑ u ∈ B.filter (· ∈ T), w u ^ 2 := by
    rw [hBin, Finset.sum_biUnion hpd]
  -- outside T
  have hBout : B.filter (· ∉ T) = C.biUnion (fun o => (N o).filter (· ∉ T)) := by
    ext u; simp [hBdef, Finset.mem_biUnion, Finset.mem_filter]; tauto
  have hterm : ∀ u ∈ B.filter (· ∉ T), (1 / κ - 1) * w u ^ 2 ≤ κ * W * w u - w u ^ 2 := by
    intro u hu
    rw [hBout, Finset.mem_biUnion] at hu
    obtain ⟨o, ho, hu⟩ := hu
    rw [Finset.mem_filter] at hu
    have h1 := hout o ho u hu.1 hu.2
    have h0 := hpos o ho u hu.1
    have : w u ^ 2 ≤ κ ^ 2 * W * w u := by nlinarith
    have e : (1 / κ - 1) * w u ^ 2 = w u ^ 2 / κ - w u ^ 2 := by ring
    rw [e]
    have : w u ^ 2 / κ ≤ κ * W * w u := by rw [div_le_iff₀ hκ0]; nlinarith
    linarith
  have hout2 : (1 / κ - 1) * ∑ u ∈ B.filter (· ∉ T), w u ^ 2 ≤
      ∑ o ∈ C, ∑ u ∈ (N o).filter (· ∉ T), (κ * W * w u - w u ^ 2) := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [hBout]
    refine sum_biUnion_le_on _ C _ (fun o ho u hu => ?_)
    rw [Finset.mem_filter] at hu
    have h1 := hout o ho u hu.1 hu.2
    have h0 := hpos o ho u hu.1
    have : κ ^ 2 * W ≤ κ * W := by nlinarith
    nlinarith
  -- named sums
  set in1 := ∑ o ∈ C, ∑ u ∈ (N o).filter (· ∈ T), w u with hin1
  set out1 := ∑ o ∈ C, ∑ u ∈ (N o).filter (· ∉ T), w u with hout1
  set in2 := ∑ o ∈ C, ∑ u ∈ (N o).filter (· ∈ T), w u ^ 2 with hin2d
  set out2 := ∑ o ∈ C, ∑ u ∈ (N o).filter (· ∉ T), w u ^ 2 with hout2d
  set Bout2 := ∑ u ∈ B.filter (· ∉ T), w u ^ 2 with hBout2
  set SC := ∑ o ∈ C, w o ^ 2 with hSC
  set WC := ∑ o ∈ C, w o with hWC
  set m : ℝ := (C.card : ℝ) with hm
  have hN1 : ∑ o ∈ C, ∑ u ∈ N o, w u = in1 + out1 := by
    rw [hin1, hout1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun o _ => splitN (fun u => w u) o)
  have hN2 : ∑ o ∈ C, ∑ u ∈ N o, w u ^ 2 = in2 + out2 := by
    rw [hin2d, hout2d, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun o _ => splitN (fun u => w u ^ 2) o)
  have hΨ' : Ψ = (SC - 2 * W * WC + m * W ^ 2) + W * (in1 + out1) - (in2 + out2) := by
    rw [hΨ, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hN1, hN2]
    congr 2
    rw [hSC, hWC, hm, Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun o _ => by push_cast; ring)
  have hΔ' : Δ = W ^ 2 + in2 + Bout2 - SC := by rw [hΔ, splitB, ← hin2]; ring
  have hQ' : Q ≤ (1 - κ) * (m * W + in1 + out1) := by
    rw [Finset.sum_add_distrib, hN1, Finset.sum_const, nsmul_eq_mul] at hQ
    linarith
  have hout2' : (1 / κ - 1) * Bout2 ≤ κ * W * out1 - out2 := by
    have : ∑ o ∈ C, ∑ u ∈ (N o).filter (· ∉ T), (κ * W * w u - w u ^ 2) = κ * W * out1 - out2 := by
      rw [hout1, hout2d, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun o _ => by rw [Finset.mul_sum, ← Finset.sum_sub_distrib])
    linarith
  have hCS : WC ^ 2 ≤ m * SC := sq_sum_le_card_mul_sum_sq
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hSC0 : 0 ≤ SC := Finset.sum_nonneg (fun o _ => sq_nonneg _)
  clear_value in1 out1 in2 out2 Bout2 SC WC m W B
  clear hterm hout2 splitB hin2 hBin hBout hpd hN1 hN2 hΨ hΔ hQ hin1 hout1 hin2d hout2d hBout2 hSC hWC hm
  -- the Cauchy–Schwarz/AM-GM step
  have hAM : 2 * κ * W * WC ≤ κ ^ 2 * m * W ^ 2 + SC := by
    rcases eq_or_lt_of_le hm0 with h0 | hpos'
    · have h2 : WC ^ 2 = 0 := by rw [← h0] at hCS; linarith [sq_nonneg WC]
      have : WC = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
      rw [this, ← h0]; linarith
    · have key : m * (κ ^ 2 * m * W ^ 2 + SC - 2 * κ * W * WC) =
          (κ * m * W - WC) ^ 2 + (m * SC - WC ^ 2) := by ring
      have : 0 ≤ m * (κ ^ 2 * m * W ^ 2 + SC - 2 * κ * W * WC) := by
        rw [key]; nlinarith [sq_nonneg (κ * m * W - WC)]
      have := (mul_nonneg_iff_of_pos_left hpos').1 this
      linarith
  -- assemble, multiplying through by κ W > 0
  have hκW : 0 < κ * W := mul_pos hκ0 hv
  have hgoal : κ * W * ((1 / κ) * (W - SC / W + Bout2 / W)) ≤
      κ * W * ((Δ + Ψ) / W - Q + ((1 - κ) / κ) * W - κ * A) := by
    have e1 : κ * W * ((1 / κ) * (W - SC / W + Bout2 / W)) = W ^ 2 - SC + Bout2 := by
      field_simp
    have e2 : κ * W * ((Δ + Ψ) / W - Q + ((1 - κ) / κ) * W - κ * A) =
        κ * (Δ + Ψ) - κ * W * Q + (1 - κ) * W ^ 2 - κ ^ 2 * W * A := by
      field_simp
    rw [e1, e2, hΔ', hΨ', hA]
    have hQW : κ * W * Q ≤ κ * W * ((1 - κ) * (m * W + in1 + out1)) :=
      mul_le_mul_of_nonneg_left hQ' hκW.le
    have hO : κ * W * ((1 / κ - 1) * Bout2) ≤ κ * W * (κ * W * out1 - out2) :=
      mul_le_mul_of_nonneg_left hout2' hκW.le
    have e3 : κ * W * ((1 / κ - 1) * Bout2) = W * Bout2 - κ * W * Bout2 := by field_simp
    rw [e3] at hO
    nlinarith
  exact le_of_mul_le_mul_left hgoal hκW

end L32Alg


open WeightedThreeSetPacking.Main
open scoped BigOperators
open Classical

namespace L32Main
open L46Aux
variable {V : Type} [Fintype V] [DecidableEq V]

/-- blockers of `v` counted through its claw, excluding `v` itself -/
noncomputable def Bl (D : Analysis V) (v : V) : Finset V :=
  (claw D v).biUnion (fun o => neighbors D {o} (D.A \ {v}))

theorem v_not_mem_Bl (D : Analysis V) (v : V) : v ∉ Bl D v := by
  intro h
  simp only [Bl, Finset.mem_biUnion] at h
  obtain ⟨o, -, ho⟩ := h
  rw [mem_neighbors] at ho
  simp at ho

theorem exch_eq (D : Analysis V) (v : V) :
    exchangeSlack D v = D.w v ^ 2 + ∑ u ∈ Bl D v, D.w u ^ 2 - ∑ o ∈ claw D v, D.w o ^ 2 := by
  unfold exchangeSlack squareMass clawNeighborhood Bl
  have hd := v_not_mem_Bl D v
  unfold Bl at hd
  rw [Finset.sum_union (Finset.disjoint_singleton_left.2 hd), Finset.sum_singleton]

theorem le_radius (l : ℕ) (hl : 1 ≤ l) : l ≤ layerExchangeRadius l := by
  unfold layerExchangeRadius
  have h1 : 1 ≤ ∑ r ∈ Finset.range (2 * l - 1), (3 * l) ^ (2 * r) := by
    have : (0 : ℕ) ∈ Finset.range (2 * l - 1) := Finset.mem_range.2 (by omega)
    calc 1 = (3 * l) ^ (2 * 0) := by simp
      _ ≤ _ := Finset.single_le_sum (f := fun r => (3 * l) ^ (2 * r)) (fun _ _ => Nat.zero_le _) this
  have h2 : 9 * l ≤ (9 * l) ^ 3 := Nat.le_self_pow (by norm_num) _
  calc l ≤ 9 * l := by omega
    _ ≤ (9 * l) ^ 3 := h2
    _ ≤ _ := Nat.le_mul_of_pos_right _ h1

theorem local_opt (D : Analysis V) (hvalid : ValidAnalysis D) (s : ℕ) (hlocal : SquareLocal D s)
    (R : Finset V) (hRA : R ⊆ D.A) (hRs : R.card ≤ s) :
    squareMass D (jointClaw D R) ≤ squareMass D (jointNeighborhood D R) := by
  set JC := jointClaw D R with hJC
  set X := JC \ D.A with hX
  have hJCmem : ∀ o ∈ JC, ∃ u ∈ R, o ∈ claw D u := by
    intro o ho; simpa [hJC, jointClaw] using ho
  have hJCcard : JC.card ≤ 3 * R.card := by
    calc JC.card ≤ ∑ u ∈ R, (claw D u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ R, 3 := Finset.sum_le_sum (fun u hu => claw_card D hvalid (hRA hu))
      _ = 3 * R.card := by simp [mul_comm]
  have hXsub : X ⊆ Finset.univ \ D.A := by
    intro o ho; simp [hX] at ho ⊢; exact ho.2
  have hXO : X ⊆ D.O := by
    intro o ho
    obtain ⟨u, -, hou⟩ := hJCmem o (Finset.mem_sdiff.1 ho).1
    exact ((mem_claw D u o).1 hou).1
  have hXind : independent D X := fun x hx y hy hxy => hvalid.2.2.1 x (hXO hx) y (hXO hy) hxy
  have hXcard : X.card ≤ 3 * s := by
    have : X.card ≤ JC.card := Finset.card_le_card Finset.sdiff_subset
    omega
  have hloc := hlocal X hXsub hXind hXcard
  have hN : neighbors D X D.A ∪ (JC ∩ D.A) ⊆ jointNeighborhood D R := by
    intro y hy
    simp only [jointNeighborhood, Finset.mem_biUnion]
    rcases Finset.mem_union.1 hy with hy | hy
    · rw [mem_neighbors] at hy
      obtain ⟨hyA, hyX | ⟨x, hxX, hadj⟩⟩ := hy
      · exact absurd hyA (Finset.mem_sdiff.1 hyX).2
      · obtain ⟨u, huR, hxu⟩ := hJCmem x (Finset.mem_sdiff.1 hxX).1
        refine ⟨u, huR, ?_⟩
        simp only [clawNeighborhood, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_biUnion]
        by_cases hyu : y = u
        · exact Or.inl hyu
        · right
          refine ⟨x, hxu, ?_⟩
          rw [mem_neighbors]
          exact ⟨Finset.mem_sdiff.2 ⟨hyA, by simpa using hyu⟩, Or.inr ⟨x, by simp, hadj⟩⟩
    · obtain ⟨hyJC, hyA⟩ := Finset.mem_inter.1 hy
      obtain ⟨u, huR, hyu⟩ := hJCmem y hyJC
      have := claw_common D hvalid hyu hyA
      subst this
      exact ⟨y, huR, by simp [clawNeighborhood]⟩
  have hdisj : Disjoint (neighbors D X D.A) (JC ∩ D.A) := by
    rw [Finset.disjoint_left]
    intro y hy hy2
    obtain ⟨hyJC, hyA⟩ := Finset.mem_inter.1 hy2
    rw [mem_neighbors] at hy
    rcases hy.2 with hyX | ⟨x, hxX, hadj⟩
    · exact (Finset.mem_sdiff.1 hyX).2 hyA
    · obtain ⟨u, -, hyu⟩ := hJCmem y hyJC
      have hyO := ((mem_claw D u y).1 hyu).1
      exact hvalid.2.2.1 x (hXO hxX) y hyO (D.graph.ne_of_adj hadj) hadj
  have hsplit : squareMass D JC = squareMass D X + squareMass D (JC ∩ D.A) := by
    unfold squareMass
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter JC D.A), Finset.sdiff_union_inter]
  calc squareMass D JC = squareMass D X + squareMass D (JC ∩ D.A) := hsplit
    _ ≤ squareMass D (neighbors D X D.A) + squareMass D (JC ∩ D.A) := by linarith
    _ = squareMass D (neighbors D X D.A ∪ (JC ∩ D.A)) := by
        unfold squareMass; rw [Finset.sum_union hdisj]
    _ ≤ squareMass D (jointNeighborhood D R) := sqm_nonneg_mono D hN

/-- the subset inequality feeding the layer-cake lemma -/
theorem subset_ineq (D : Analysis V) (hvalid : ValidAnalysis D) (s : ℕ) (hlocal : SquareLocal D s)
    (U : Finset V) (hUA : U ⊆ D.A) (hUs : U.card ≤ s) :
    0 ≤ ∑ v ∈ U, (exchangeSlack D v - ∑ t ∈ (Bl D v).filter (· ∈ U), D.w t ^ 2) := by
  have hloc := local_opt D hvalid s hlocal U hUA hUs
  -- claws are disjoint
  have hpd : (U : Set V).PairwiseDisjoint (claw D) := by
    intro v _ v' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro o h1 h2
    rw [mem_claw] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have hJC : squareMass D (jointClaw D U) = ∑ v ∈ U, ∑ o ∈ claw D v, D.w o ^ 2 := by
    unfold squareMass jointClaw; rw [Finset.sum_biUnion hpd]
  have hsub : jointNeighborhood D U ⊆ U ∪ U.biUnion (fun v => (Bl D v).filter (· ∉ U)) := by
    intro y hy
    simp only [jointNeighborhood, Finset.mem_biUnion, clawNeighborhood, Finset.mem_union,
      Finset.mem_singleton] at hy
    obtain ⟨v, hvU, hy | hy⟩ := hy
    · subst hy; exact Finset.mem_union_left _ hvU
    · by_cases hyU : y ∈ U
      · exact Finset.mem_union_left _ hyU
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨v, hvU, ?_⟩)
        rw [Finset.mem_filter]
        exact ⟨by simpa [Bl] using hy, hyU⟩
  have hJN : squareMass D (jointNeighborhood D U) ≤
      ∑ v ∈ U, D.w v ^ 2 + ∑ v ∈ U, ∑ t ∈ (Bl D v).filter (· ∉ U), D.w t ^ 2 := by
    unfold squareMass
    calc ∑ v ∈ jointNeighborhood D U, D.w v ^ 2
        ≤ ∑ v ∈ U ∪ U.biUnion (fun v => (Bl D v).filter (· ∉ U)), D.w v ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ ≤ ∑ v ∈ U, D.w v ^ 2 + ∑ v ∈ U.biUnion (fun v => (Bl D v).filter (· ∉ U)), D.w v ^ 2 := by
          have := Finset.sum_union_inter (s₁ := U)
            (s₂ := U.biUnion (fun v => (Bl D v).filter (· ∉ U))) (f := fun v => D.w v ^ 2)
          have h0 : 0 ≤ ∑ v ∈ U ∩ U.biUnion (fun v => (Bl D v).filter (· ∉ U)), D.w v ^ 2 :=
            Finset.sum_nonneg (fun _ _ => sq_nonneg _)
          linarith
      _ ≤ _ := by
          have := L32Alg.sum_biUnion_le_on (fun v => D.w v ^ 2) U
            (fun v => (Bl D v).filter (· ∉ U)) (fun _ _ _ _ => sq_nonneg _)
          linarith
  have hrw : ∀ v ∈ U, exchangeSlack D v - ∑ t ∈ (Bl D v).filter (· ∈ U), D.w t ^ 2 =
      D.w v ^ 2 + ∑ t ∈ (Bl D v).filter (· ∉ U), D.w t ^ 2 - ∑ o ∈ claw D v, D.w o ^ 2 := by
    intro v _
    rw [exch_eq, ← Finset.sum_filter_add_sum_filter_not (Bl D v) (· ∈ U)]
    ring
  rw [Finset.sum_congr rfl hrw, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

theorem arcLayer_le (D : Analysis V) (e : V × V × V) : arcLayer D e ≤ 4 := by
  unfold arcLayer; split_ifs <;> norm_num

theorem mem_N (D : Analysis V) (o v u : V) :
    u ∈ neighbors D {o} (D.A \ {v}) ↔ u ∈ D.A ∧ u ≠ v ∧ (u = o ∨ D.graph.Adj o u) := by
  rw [mem_neighbors]; simp [and_assoc]

theorem nbr_mass (D : Analysis V) (o : V) (Y : Finset V) :
    mass D (neighbors D {o} Y) = ∑ y ∈ Y,
      if (y ∈ ({o} : Finset V) ∨ ∃ x ∈ ({o} : Finset V), D.graph.Adj x y) then D.w y else 0 := by
  unfold mass neighbors; rw [Finset.sum_filter]

theorem credit_le (D : Analysis V) (hvalid : ValidAnalysis D) (hparameters : LayerParameters D)
    (v o : V) (hvA : v ∈ D.A) :
    ∑ i ∈ Finset.range 3, (1 - D.threshold i) * mass D (neighbors D {o} (layerClass D (i+2))) ≤
      (1 - D.threshold 2) * (D.w v + mass D (neighbors D {o} (D.A \ {v}))) := by
  obtain ⟨-, hth, hrec⟩ := hparameters
  have ht0 := hth 0 (by norm_num); have ht1 := hth 1 (by norm_num); have ht2 := hth 2 (by norm_num)
  have h1 : D.threshold 1 = D.threshold 0 ^ 2 := hrec 0 (by norm_num)
  have h2 : D.threshold 2 = D.threshold 1 ^ 2 := hrec 1 (by norm_num)
  have h01 : D.threshold 1 ≤ D.threshold 0 := by rw [h1]; nlinarith
  have h12 : D.threshold 2 ≤ D.threshold 1 := by rw [h2]; nlinarith
  set f : V → ℝ := fun y =>
    if (y ∈ ({o} : Finset V) ∨ ∃ x ∈ ({o} : Finset V), D.graph.Adj x y) then D.w y else 0 with hf
  have hf0 : ∀ y ∈ D.A, 0 ≤ f y := by
    intro y hy; simp only [hf]; split_ifs
    · exact (hvalid.1 y (Finset.mem_union_left _ hy)).le
    · exact le_refl _
  have hR21 := remaining_succ_subset D 1
  have hR32 := remaining_succ_subset D 2
  have hR1A := remaining_subset_A D 1
  have m2 : mass D (neighbors D {o} (layerClass D 2)) = ∑ y ∈ remaining D 1 \ remaining D 2, f y :=
    nbr_mass D o _
  have m3 : mass D (neighbors D {o} (layerClass D 3)) = ∑ y ∈ remaining D 2 \ remaining D 3, f y :=
    nbr_mass D o _
  have m4 : mass D (neighbors D {o} (layerClass D 4)) = ∑ y ∈ remaining D 3, f y :=
    nbr_mass D o _
  have mN : mass D (neighbors D {o} (D.A \ {v})) = ∑ y ∈ D.A \ {v}, f y := nbr_mass D o _
  have s1 := Finset.sum_sdiff (f := f) hR32
  have s2 := Finset.sum_sdiff (f := f) hR21
  have s3 := Finset.sum_sdiff (f := f) (Finset.singleton_subset_iff.2 hvA)
  have s4 : ∑ y ∈ remaining D 1, f y ≤ ∑ y ∈ D.A, f y :=
    Finset.sum_le_sum_of_subset_of_nonneg hR1A (fun y hy _ => hf0 y hy)
  have fv : f v ≤ D.w v := by
    simp only [hf]; split_ifs
    · exact le_refl _
    · exact (hvalid.1 v (Finset.mem_union_left _ hvA)).le
  have n2 : 0 ≤ ∑ y ∈ remaining D 1 \ remaining D 2, f y :=
    Finset.sum_nonneg (fun y hy => hf0 y (hR1A (Finset.mem_sdiff.1 hy).1))
  have n3 : 0 ≤ ∑ y ∈ remaining D 2 \ remaining D 3, f y :=
    Finset.sum_nonneg (fun y hy => hf0 y (hR1A (hR21 (Finset.mem_sdiff.1 hy).1)))
  have n4 : 0 ≤ ∑ y ∈ remaining D 3, f y :=
    Finset.sum_nonneg (fun y hy => hf0 y (hR1A (hR21 (hR32 hy))))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [m2, m3, m4, mN]
  rw [Finset.sum_singleton] at s3
  have a2 : (1 - D.threshold 0) * ∑ y ∈ remaining D 1 \ remaining D 2, f y ≤
      (1 - D.threshold 2) * ∑ y ∈ remaining D 1 \ remaining D 2, f y :=
    mul_le_mul_of_nonneg_right (by linarith) n2
  have a3 : (1 - D.threshold 1) * ∑ y ∈ remaining D 2 \ remaining D 3, f y ≤
      (1 - D.threshold 2) * ∑ y ∈ remaining D 2 \ remaining D 3, f y :=
    mul_le_mul_of_nonneg_right (by linarith) n3
  have hk : 0 ≤ 1 - D.threshold 2 := by linarith [ht2.2]
  have tot : ∑ y ∈ remaining D 1 \ remaining D 2, f y + ∑ y ∈ remaining D 2 \ remaining D 3, f y
      + ∑ y ∈ remaining D 3, f y ≤ D.w v + ∑ y ∈ D.A \ {v}, f y := by linarith
  have := mul_le_mul_of_nonneg_left tot hk
  nlinarith

theorem per_vertex (D : Analysis V) (hvalid : ValidAnalysis D) (hparameters : LayerParameters D)
    (hgirth : FinalHighGirth D) (T : Finset V) (v0 : V) (hT : T = component D 3 D.A v0)
    (hTA : T ⊆ D.A) (hTcard : T.card < D.cutoff) (v : V) (hv : v ∈ T) :
    (1 / D.threshold 2) * (D.w v - (∑ o ∈ claw D v, D.w o ^ 2) / D.w v +
        (∑ u ∈ (Bl D v).filter (· ∉ T), D.w u ^ 2) / D.w v) ≤
      (exchangeSlack D v / D.w v + separationSlack D v / D.w v) -
        (∑ o ∈ claw D v, ∑ i ∈ Finset.range 3,
          (1 - D.threshold i) * mass D (neighbors D {o} (layerClass D (i+2)))) +
        ((1 - D.threshold 2) / D.threshold 2) * D.w v -
        D.threshold 2 * ∑ o ∈ claw D v,
          ∑ u ∈ (neighbors D {o} (D.A \ {v})).filter (· ∈ T), D.w u := by
  have hvA := hTA hv
  have hwv : 0 < D.w v := hvalid.1 v (Finset.mem_union_left _ hvA)
  have hpar := hparameters
  obtain ⟨-, hth, hrec⟩ := hparameters
  have hk := hth 2 (by norm_num)
  have h3 : D.threshold 3 = D.threshold 2 ^ 2 := hrec 2 (by norm_num)
  have hout : ∀ o ∈ claw D v, ∀ u ∈ neighbors D {o} (D.A \ {v}), u ∉ T →
      D.w u ≤ D.threshold 2 ^ 2 * D.w v := by
    intro o ho u hu huT
    by_contra hc
    rw [not_le] at hc
    have huA := ((mem_N D o v u).1 hu).1
    have hlt : D.threshold 3 < D.w u / D.w v := by rw [h3, lt_div_iff₀ hwv]; exact hc
    have he : (o, u, v) ∈ arcs D := by
      simp only [arcs, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hvA, ho, hu⟩
    have hlay : arcLayer D (o, u, v) ≤ 3 := by
      unfold arcLayer; dsimp only
      split_ifs <;> norm_num
    have hlink : linked D 3 D.A v u := ⟨hvA, huA, (o, u, v), he, hlay, Or.inr ⟨rfl, rfl⟩⟩
    apply huT
    rw [hT] at hv ⊢
    simp only [component, Finset.mem_filter] at hv ⊢
    exact ⟨huA, hv.2.tail hlink⟩
  have hpos : ∀ o ∈ claw D v, ∀ u ∈ neighbors D {o} (D.A \ {v}), 0 ≤ D.w u := by
    intro o _ u hu
    exact (hvalid.1 u (Finset.mem_union_left _ ((mem_N D o v u).1 hu).1)).le
  have hdisj : ∀ o ∈ claw D v, ∀ o' ∈ claw D v, o ≠ o' → ∀ u ∈ neighbors D {o} (D.A \ {v}),
      u ∈ T → u ∉ neighbors D {o'} (D.A \ {v}) := by
    intro o ho o' ho' hne u hu huT hu'
    obtain ⟨huA, huv, hou⟩ := (mem_N D o v u).1 hu
    obtain ⟨-, -, hou'⟩ := (mem_N D o' v u).1 hu'
    have adj_of : ∀ p ∈ claw D v, (u = p ∨ D.graph.Adj p u) → D.graph.Adj p u ∧ D.graph.Adj p v := by
      intro p hp hpu
      have hpu' : D.graph.Adj p u := by
        rcases hpu with h | h
        · subst h; exact absurd (claw_common D hvalid hp huA) huv
        · exact h
      refine ⟨hpu', ?_⟩
      rcases (claw_adj D hvalid hp).2 with h | h
      · subst h; exact absurd hpu' (hvalid.2.1 p hvA u huA (Ne.symm huv))
      · exact h
    obtain ⟨hou1, hov1⟩ := adj_of o ho hou
    obtain ⟨hou2, hov2⟩ := adj_of o' ho' hou'
    have hcard2 : 2 ≤ T.card := by
      have : ({u, v} : Finset V) ⊆ T := by
        intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      have h2 := Finset.card_le_card this
      rw [Finset.card_pair huv] at h2; exact h2
    let P : D.graph.Walk v u :=
      SimpleGraph.Walk.cons hov1.symm (SimpleGraph.Walk.cons hou1 SimpleGraph.Walk.nil)
    let Q : D.graph.Walk v u :=
      SimpleGraph.Walk.cons hov2.symm (SimpleGraph.Walk.cons hou2 SimpleGraph.Walk.nil)
    have mkpath : ∀ p : V, ∀ (h1 : D.graph.Adj v p) (h2 : D.graph.Adj p u),
        (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil)).IsPath := by
      intro p h1 h2
      have hvp : v ≠ p := D.graph.ne_of_adj h1
      have hpu : p ≠ u := D.graph.ne_of_adj h2
      simp only [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.isPath_iff_eq_nil,
        SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false, true_and]
      exact ⟨hpu, fun h => h.elim hvp (fun h => huv h.symm)⟩
    have hPQ : P ≠ Q := by
      intro h
      have := congrArg SimpleGraph.Walk.support h
      simp [P, Q] at this
      exact hne this
    have hg := L42Aux.egirth_le_of_two_paths P Q (mkpath _ _ _) (mkpath _ _ _) hPQ
    have hPl : P.length + Q.length = 4 := rfl
    rw [hPl] at hg
    unfold FinalHighGirth at hgirth
    have := lt_of_lt_of_le hgirth hg
    have h4 : 2 * (D.cutoff - 1) < 4 := by exact_mod_cast this
    omega
  have hΨ : separationSlack D v = ∑ o ∈ claw D v, ((D.w o - D.w v) ^ 2 +
      D.w v * ∑ u ∈ neighbors D {o} (D.A \ {v}), D.w u -
      ∑ u ∈ neighbors D {o} (D.A \ {v}), D.w u ^ 2) := by
    unfold separationSlack mass squareMass; rfl
  have hQ : (∑ o ∈ claw D v, ∑ i ∈ Finset.range 3,
          (1 - D.threshold i) * mass D (neighbors D {o} (layerClass D (i+2)))) ≤
      (1 - D.threshold 2) * ∑ o ∈ claw D v,
        (D.w v + ∑ u ∈ neighbors D {o} (D.A \ {v}), D.w u) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun o _ => credit_le D hvalid hpar v o hvA)
  have := L32Alg.vertex_bound D.w v (claw D v) (fun o => neighbors D {o} (D.A \ {v})) T
    (D.threshold 2) hk.1 hk.2 hwv hout hpos hdisj _ _ _ _ (exch_eq D v) hΨ hQ rfl
  rw [add_div] at this
  exact this

theorem arcs_sum (D : Analysis V) (T : Finset V) (hTA : T ⊆ D.A) :
    ∑ e ∈ internalArcs D T 4, D.w e.2.1 =
      ∑ v ∈ T, ∑ o ∈ claw D v, ∑ u ∈ (neighbors D {o} (D.A \ {v})).filter (· ∈ T), D.w u := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := internalArcs D T 4) (t := T)
    (g := fun e => e.2.2) (by
      intro e he; simp only [internalArcs, Finset.mem_filter] at he; exact he.2.2.1)]
  apply Finset.sum_congr rfl
  intro v hv
  rw [← Finset.sum_fiberwise_of_maps_to (t := claw D v) (g := fun e => e.1) (by
      intro e he
      simp only [internalArcs, arcs, Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact he.2 ▸ he.1.1.2.1)]
  apply Finset.sum_congr rfl
  intro o ho
  have hset : ((internalArcs D T 4).filter (fun e => e.2.2 = v)).filter (fun e => e.1 = o) =
      ((neighbors D {o} (D.A \ {v})).filter (· ∈ T)).image (fun u => (o, u, v)) := by
    ext ⟨a, b, c⟩
    simp only [internalArcs, arcs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨⟨-, -, hb⟩, hbT, -, -⟩, rfl⟩, rfl⟩
      exact ⟨b, ⟨hb, hbT⟩, rfl, rfl, rfl⟩
    · rintro ⟨u, ⟨hu, huT⟩, rfl, rfl, rfl⟩
      exact ⟨⟨⟨⟨hTA hv, ho, hu⟩, huT, hv, arcLayer_le D _⟩, rfl⟩, rfl⟩
  rw [hset, Finset.sum_image]
  intro x _ y _ h
  simp only [Prod.mk.injEq] at h
  exact h.2.1

theorem main {V : Type} [Fintype V] [DecidableEq V] (D : Analysis V) (hvalid : ValidAnalysis D)
    (hparameters : LayerParameters D) (hgirth : FinalHighGirth D)
    (hlocal : SquareLocal D (layerExchangeRadius D.cutoff)) (T : Finset V)
    (hfinal : FinalComponent D T) :
    slackSum D T ≥ layerCredit D T + (rho (1 - D.threshold 2) - 3 * (1 - D.threshold 2)) * mass D T +
      D.threshold 2 * ∑ e ∈ internalArcs D T 4, D.w e.2.1 := by
  obtain ⟨v0, -, hT, hTA, hTcard⟩ := finalComponent_spec D hfinal
  have hpar := hparameters
  obtain ⟨hcut, hth, -⟩ := hparameters
  have hk := hth 2 (by norm_num)
  have hk0 := hk.1
  have hwpos : ∀ v ∈ T, 0 < D.w v := fun v hv => hvalid.1 v (Finset.mem_union_left _ (hTA hv))
  have hB : ∀ h ∈ T, ∀ t ∈ Bl D h, t ∈ T → D.w t ≤ D.w h := by
    intro h _ t ht _
    simp only [Bl, Finset.mem_biUnion] at ht
    obtain ⟨o, ho, hto⟩ := ht
    obtain ⟨hoO, hc⟩ := (mem_claw D h o).1 ho
    have := (hvalid.2.2.2.2.2 o hoO).2 t (by
      rw [mem_neighbors] at hto ⊢
      exact ⟨(Finset.mem_sdiff.1 hto.1).1, hto.2⟩)
    rwa [hc] at this
  have hrad : T.card ≤ layerExchangeRadius D.cutoff :=
    le_trans hTcard.le (le_radius D.cutoff (by omega))
  have hG : ∀ U ⊆ T, 0 ≤ ∑ v ∈ U, (exchangeSlack D v - ∑ t ∈ (Bl D v).filter (· ∈ U), D.w t ^ 2) :=
    fun U hU => subset_ineq D hvalid _ hlocal U (hU.trans hTA)
      ((Finset.card_le_card hU).trans hrad)
  have hlc := L32Alg.layer_cake T D.w (exchangeSlack D) (Bl D) hwpos hB hG
  have hpv := fun v hv => per_vertex D hvalid hpar hgirth T v0 hT hTA hTcard v hv
  have hsum := Finset.sum_le_sum hpv
  have hL : ∀ v ∈ T, (1 / D.threshold 2) * (D.w v - (∑ o ∈ claw D v, D.w o ^ 2) / D.w v +
        (∑ u ∈ (Bl D v).filter (· ∉ T), D.w u ^ 2) / D.w v) =
      (1 / D.threshold 2) * ((exchangeSlack D v - ∑ t ∈ (Bl D v).filter (· ∈ T), D.w t ^ 2) / D.w v) := by
    intro v hv
    have hw := (hwpos v hv).ne'
    rw [exch_eq, ← Finset.sum_filter_add_sum_filter_not (Bl D v) (· ∈ T)]
    field_simp
    ring
  rw [Finset.sum_congr rfl hL, ← Finset.mul_sum] at hsum
  have hnn : 0 ≤ (1 / D.threshold 2) *
      ∑ v ∈ T, (exchangeSlack D v - ∑ t ∈ (Bl D v).filter (· ∈ T), D.w t ^ 2) / D.w v :=
    mul_nonneg (by positivity) hlc
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  have hrho : rho (1 - D.threshold 2) - 3 * (1 - D.threshold 2) =
      -((1 - D.threshold 2) / D.threshold 2) := by
    unfold rho
    rw [show 1 - (1 - D.threshold 2) = D.threshold 2 by ring]
    ring
  rw [hrho, arcs_sum D T hTA]
  have e1 : slackSum D T = ∑ v ∈ T, (exchangeSlack D v / D.w v + separationSlack D v / D.w v) := rfl
  have e2 : layerCredit D T = ∑ v ∈ T, ∑ o ∈ claw D v, ∑ i ∈ Finset.range 3,
      (1 - D.threshold i) * mass D (neighbors D {o} (layerClass D (i+2))) := rfl
  have e3 : mass D T = ∑ v ∈ T, D.w v := rfl
  rw [e1, e2, e3]
  linarith

end L32Main


open WeightedThreeSetPacking.Main
open scoped BigOperators
open Classical

namespace NFLay
open L46Aux
variable {V : Type} [Fintype V] [DecidableEq V]

theorem mem_R_succ (D : Analysis V) (k : ℕ) (v : V) :
    v ∈ remaining D (k+1) ↔ v ∈ remaining D k ∧
      (component D (k+1) (remaining D k) v).card < D.cutoff ∧
      (k = 0 ∨ component D (k+1) (remaining D k) v = component D (k+1) D.A v) := by
  conv_lhs => rw [remaining]
  simp only [Finset.mem_filter]

theorem status_eq (D : Analysis V) (k : ℕ) {x y : V} (h : linked D (k+1) (remaining D k) x y) :
    x ∈ remaining D (k+1) ↔ y ∈ remaining D (k+1) := by
  have e1 := component_eq_of_reach D (k+1) _ (Relation.ReflTransGen.single h)
  have e2 := component_eq_of_reach D (k+1) D.A
    (Relation.ReflTransGen.single (linked_mono D (k+1) (remaining_subset_A D k) h))
  rw [mem_R_succ, mem_R_succ, e1, e2]
  simp [h.1, h.2.1]

theorem R_anti (D : Analysis V) {j k : ℕ} (h : j ≤ k) : remaining D k ⊆ remaining D j := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact (remaining_succ_subset D _).trans ih

noncomputable def lvl (D : Analysis V) (u : V) : ℕ :=
  if u ∉ remaining D 1 then 1 else if u ∉ remaining D 2 then 2 else
  if u ∉ remaining D 3 then 3 else 4

theorem lvl_ge (D : Analysis V) (u : V) : 1 ≤ lvl D u ∧ lvl D u ≤ 4 := by
  unfold lvl; split_ifs <;> norm_num

theorem mem_R_iff (D : Analysis V) {u : V} (hu : u ∈ D.A) {k : ℕ} (hk : k ≤ 3) :
    u ∈ remaining D k ↔ k < lvl D u := by
  have h21 := remaining_succ_subset D 1
  have h32 := remaining_succ_subset D 2
  have hR0 : remaining D 0 = D.A := rfl
  by_cases h1 : u ∈ remaining D 1 <;> by_cases h2 : u ∈ remaining D 2 <;>
    by_cases h3 : u ∈ remaining D 3
  all_goals first
    | exact absurd (h32 h3) h2
    | exact absurd (h21 h2) h1
    | (have hl : lvl D u = (if u ∉ remaining D 1 then 1 else if u ∉ remaining D 2 then 2 else
          if u ∉ remaining D 3 then 3 else 4) := rfl
       simp only [h1, h2, h3, not_true, not_false_eq_true, if_true, if_false] at hl
       rw [hl]
       interval_cases k <;> simp [hR0, hu, h1, h2, h3])

theorem mem_layerClass (D : Analysis V) (u : V) {q : ℕ} (hq1 : 1 ≤ q) (hq4 : q ≤ 4) :
    u ∈ layerClass D q ↔ u ∈ D.A ∧ lvl D u = q := by
  have hRA := remaining_subset_A D
  by_cases hu : u ∈ D.A
  · have r1 := mem_R_iff D hu (k := 1) (by norm_num)
    have r2 := mem_R_iff D hu (k := 2) (by norm_num)
    have r3 := mem_R_iff D hu (k := 3) (by norm_num)
    have hl := lvl_ge D u
    interval_cases q <;> simp only [layerClass, Finset.mem_sdiff, r1, r2, r3, hu, true_and] <;> omega
  · have : u ∉ layerClass D q := by
      intro h
      interval_cases q
      · exact hu (Finset.mem_sdiff.1 h).1
      · exact hu (hRA 1 (Finset.mem_sdiff.1 h).1)
      · exact hu (hRA 2 (Finset.mem_sdiff.1 h).1)
      · exact hu (hRA 3 h)
    simp [this, hu]

theorem arcLayer_ge_one (D : Analysis V) (e : V × V × V) : 1 ≤ arcLayer D e := by
  unfold arcLayer; split_ifs <;> norm_num

/-- An arc between two different layer classes has layer at least the larger class. -/
theorem layer_ge_lvl (D : Analysis V) {x y : V} (hx : x ∈ D.A) (hy : y ∈ D.A)
    (hne : lvl D x ≠ lvl D y) {e : V × V × V} (he : e ∈ arcs D)
    (hends : (e.2.1 = x ∧ e.2.2 = y) ∨ (e.2.1 = y ∧ e.2.2 = x)) :
    max (lvl D x) (lvl D y) ≤ arcLayer D e := by
  have hlink : ∀ I : Finset V, x ∈ I → y ∈ I → linked D (arcLayer D e) I x y :=
    fun I hxI hyI => ⟨hxI, hyI, e, he, le_refl _, hends⟩
  -- reduce to the ordered case
  have key : ∀ x y : V, x ∈ D.A → y ∈ D.A → lvl D x < lvl D y →
      (∀ I : Finset V, x ∈ I → y ∈ I → linked D (arcLayer D e) I x y) →
      lvl D y ≤ arcLayer D e := by
    intro x y hx hy hlt hl
    by_contra hcon
    push Not at hcon
    set L := arcLayer D e with hL
    have hL1 : 1 ≤ L := arcLayer_ge_one D e
    have hly := lvl_ge D y
    have hlx := lvl_ge D x
    by_cases hLm : L ≤ lvl D x
    · -- same status from stage L-1 on
      have st : ∀ k, L - 1 ≤ k → k ≤ 3 → (x ∈ remaining D k ↔ y ∈ remaining D k) := by
        intro k hk1 hk3
        induction k with
        | zero =>
          rw [mem_R_iff D hx (by omega), mem_R_iff D hy (by omega)]; omega
        | succ k ih =>
          by_cases hk : L - 1 ≤ k
          · have ih' := ih hk (by omega)
            by_cases hxk : x ∈ remaining D k
            · have hyk := ih'.1 hxk
              exact status_eq D k (by
                obtain ⟨h1, h2, f, hf, hfl, hfe⟩ := hl (remaining D k) hxk hyk
                exact ⟨h1, h2, f, hf, le_trans hfl (by omega), hfe⟩)
            · have hyk : y ∉ remaining D k := fun h => hxk (ih'.2 h)
              exact ⟨fun h => absurd (remaining_succ_subset D k h) hxk,
                fun h => absurd (remaining_succ_subset D k h) hyk⟩
          · have hk' : k + 1 = L - 1 := by omega
            rw [mem_R_iff D hx (by omega), mem_R_iff D hy (by omega)]; omega
      have := st (lvl D x) (by omega) (by omega)
      rw [mem_R_iff D hx (by omega), mem_R_iff D hy (by omega)] at this
      omega
    · push Not at hLm
      have hyL1 : y ∈ remaining D (L - 1) := (mem_R_iff D hy (by omega)).2 (by omega)
      have hxL1 : x ∉ remaining D (L - 1) := fun h => by
        rw [mem_R_iff D hx (by omega)] at h; omega
      have hyL : y ∈ remaining D (L - 1 + 1) := (mem_R_iff D hy (by omega)).2 (by omega)
      rw [mem_R_succ] at hyL
      obtain ⟨-, -, h0 | hcomp⟩ := hyL
      · omega
      have hxc : x ∈ component D (L - 1 + 1) D.A y := by
        simp only [component, Finset.mem_filter]
        refine ⟨hx, Relation.ReflTransGen.single ?_⟩
        rw [show L - 1 + 1 = L by omega]
        exact linked_symm D _ _ (hl D.A hx hy)
      rw [← hcomp] at hxc
      exact hxL1 (Finset.mem_filter.1 hxc).1
  rcases lt_or_gt_of_ne hne with h | h
  · rw [max_eq_right h.le]; exact key x y hx hy h hlink
  · rw [max_eq_left h.le]
    exact key y x hy hx h (fun I hyI hxI => linked_symm D _ _ (hlink I hxI hyI))

end NFLay


open WeightedThreeSetPacking.Main
open scoped BigOperators
open Classical

namespace NFA
open L46Aux L32Main NFLay
variable {V : Type} [Fintype V] [DecidableEq V]

/-- talon neighbourhood -/
noncomputable abbrev Nb (D : Analysis V) (v o : V) : Finset V := neighbors D {o} (D.A \ {v})

theorem Bl_eq (D : Analysis V) (v : V) : Bl D v = (claw D v).biUnion (Nb D v) := rfl

theorem disjN (D : Analysis V) (hvalid : ValidAnalysis D) (hgirth : (4 : ℕ∞) < D.graph.egirth)
    {v : V} (hvA : v ∈ D.A) {o o' : V} (ho : o ∈ claw D v) (ho' : o' ∈ claw D v) (hne : o ≠ o') :
    Disjoint (Nb D v o) (Nb D v o') := by
  rw [Finset.disjoint_left]
  intro u hu hu'
  obtain ⟨huA, huv, hou⟩ := (mem_N D o v u).1 hu
  obtain ⟨-, -, hou'⟩ := (mem_N D o' v u).1 hu'
  have adj_of : ∀ p ∈ claw D v, (u = p ∨ D.graph.Adj p u) → D.graph.Adj p u ∧ D.graph.Adj p v := by
    intro p hp hpu
    have hpu' : D.graph.Adj p u := by
      rcases hpu with h | h
      · subst h; exact absurd (claw_common D hvalid hp huA) huv
      · exact h
    refine ⟨hpu', ?_⟩
    rcases (claw_adj D hvalid hp).2 with h | h
    · subst h; exact absurd hpu' (hvalid.2.1 p hvA u huA (Ne.symm huv))
    · exact h
  obtain ⟨hou1, hov1⟩ := adj_of o ho hou
  obtain ⟨hou2, hov2⟩ := adj_of o' ho' hou'
  let P : D.graph.Walk v u :=
    SimpleGraph.Walk.cons hov1.symm (SimpleGraph.Walk.cons hou1 SimpleGraph.Walk.nil)
  let Q : D.graph.Walk v u :=
    SimpleGraph.Walk.cons hov2.symm (SimpleGraph.Walk.cons hou2 SimpleGraph.Walk.nil)
  have mkpath : ∀ p : V, ∀ (h1 : D.graph.Adj v p) (h2 : D.graph.Adj p u),
      (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil)).IsPath := by
    intro p h1 h2
    have hvp : v ≠ p := D.graph.ne_of_adj h1
    have hpu : p ≠ u := D.graph.ne_of_adj h2
    simp only [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.isPath_iff_eq_nil,
      SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false, true_and]
    exact ⟨hpu, fun h => h.elim hvp (fun h => huv h.symm)⟩
  have hPQ : P ≠ Q := by
    intro h
    have := congrArg SimpleGraph.Walk.support h
    simp [P, Q] at this
    exact hne this
  have hg := L42Aux.egirth_le_of_two_paths P Q (mkpath _ _ _) (mkpath _ _ _) hPQ
  have hPl : P.length + Q.length = 4 := rfl
  rw [hPl] at hg
  exact absurd (lt_of_lt_of_le hgirth hg) (lt_irrefl _)

theorem sum_Bl (D : Analysis V) (hvalid : ValidAnalysis D) (hgirth : (4 : ℕ∞) < D.graph.egirth)
    {v : V} (hvA : v ∈ D.A) (f : V → ℝ) :
    ∑ u ∈ Bl D v, f u = ∑ o ∈ claw D v, ∑ u ∈ Nb D v o, f u := by
  rw [Bl_eq, Finset.sum_biUnion]
  intro o ho o' ho' hne
  exact disjN D hvalid hgirth hvA ho ho' hne

theorem psi_eq (D : Analysis V) (hvalid : ValidAnalysis D) (hgirth : (4 : ℕ∞) < D.graph.egirth)
    {v : V} (hvA : v ∈ D.A) :
    separationSlack D v = ∑ o ∈ claw D v, (D.w o - D.w v) ^ 2 +
      ∑ u ∈ Bl D v, (D.w v * D.w u - D.w u ^ 2) := by
  rw [sum_Bl D hvalid hgirth hvA, ← Finset.sum_add_distrib]
  unfold separationSlack mass squareMass
  refine Finset.sum_congr rfl (fun o _ => ?_)
  rw [Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]

/-- the layer coefficient `κ'` of a vertex -/
noncomputable def kp (D : Analysis V) (u : V) : ℝ :=
  if lvl D u = 1 then 1 else if lvl D u = 2 then kappa 0 else if lvl D u = 3 then kappa 1
  else kappa 2

theorem credit_pt (D : Analysis V) (hpar : FixedParameters D) {y : V} (hy : y ∈ D.A) :
    ∑ i ∈ Finset.range 3, (1 - D.threshold i) * (if y ∈ layerClass D (i+2) then D.w y else 0) =
      (1 - kp D y) * D.w y := by
  obtain ⟨-, hth⟩ := hpar
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [hth 0 (by norm_num), hth 1 (by norm_num), hth 2 (by norm_num)]
  have h2 := mem_layerClass D y (q := 2) (by norm_num) (by norm_num)
  have h3 := mem_layerClass D y (q := 3) (by norm_num) (by norm_num)
  have h4 := mem_layerClass D y (q := 4) (by norm_num) (by norm_num)
  have hl := lvl_ge D y
  unfold kp
  simp only [show (0:ℕ) + 2 = 2 from rfl, show (1:ℕ) + 2 = 3 from rfl,
    show (2:ℕ) + 2 = 4 from rfl, h2, h3, h4, hy, true_and]
  rcases (by omega : lvl D y = 1 ∨ lvl D y = 2 ∨ lvl D y = 3 ∨ lvl D y = 4) with h | h | h | h <;>
    simp [h]

theorem nbr_class (D : Analysis V) (hvalid : ValidAnalysis D) {v o : V} (ho : o ∈ claw D v)
    (k : ℕ) (hk : layerClass D k ⊆ D.A) :
    neighbors D {o} (layerClass D k) = (insert v (Nb D v o)).filter (· ∈ layerClass D k) := by
  ext y
  simp only [mem_neighbors, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hyk, hy⟩
    refine ⟨?_, hyk⟩
    by_cases hyv : y = v
    · exact Or.inl hyv
    · right
      refine ⟨by simp [hk hyk, hyv], ?_⟩
      rcases hy with h | ⟨x, hx, hadj⟩
      · exact Or.inl h
      · exact Or.inr ⟨x, hx, hadj⟩
  · rintro ⟨hy, hyk⟩
    refine ⟨hyk, ?_⟩
    rcases hy with rfl | hy
    · rcases (claw_adj D hvalid ho).2 with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨o, rfl, h⟩
    · exact hy.2

theorem credit_eq (D : Analysis V) (hvalid : ValidAnalysis D) (hpar : FixedParameters D)
    (hgirth : (4 : ℕ∞) < D.graph.egirth) {v : V} (hvA : v ∈ D.A) :
    ∑ o ∈ claw D v, ∑ i ∈ Finset.range 3,
        (1 - D.threshold i) * mass D (neighbors D {o} (layerClass D (i+2))) =
      (claw D v).card * ((1 - kp D v) * D.w v) + ∑ u ∈ Bl D v, (1 - kp D u) * D.w u := by
  rw [sum_Bl D hvalid hgirth hvA, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun o ho => ?_)
  have hcls : ∀ k, 2 ≤ k → k ≤ 4 → layerClass D k ⊆ D.A := by
    intro k hk2 hk4 y hy
    exact ((mem_layerClass D y (by omega) hk4).1 hy).1
  have hX : ∀ y ∈ insert v (Nb D v o), y ∈ D.A := by
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hvA
    · exact ((mem_N D o v y).1 hy).1
  have hm : ∀ i ∈ Finset.range 3, (1 - D.threshold i) * mass D (neighbors D {o} (layerClass D (i+2))) =
      ∑ y ∈ insert v (Nb D v o), (1 - D.threshold i) *
        (if y ∈ layerClass D (i+2) then D.w y else 0) := by
    intro i hi
    have hi3 := Finset.mem_range.1 hi
    rw [nbr_class D hvalid ho (i+2) (hcls (i+2) (by omega) (by omega)), mass, Finset.sum_filter,
      Finset.mul_sum]
  rw [Finset.sum_congr rfl hm, Finset.sum_comm]
  have hvN : v ∉ Nb D v o := by rw [mem_N]; simp
  rw [Finset.sum_insert hvN, credit_pt D hpar hvA, Nat.cast_one, one_mul]
  congr 1
  exact Finset.sum_congr rfl (fun y hy => credit_pt D hpar (hX y (Finset.mem_insert_of_mem hy)))

end NFA


open WeightedThreeSetPacking.Main
open scoped BigOperators
open Classical

namespace NFB
open L46Aux L32Main NFLay NFA
variable {V : Type} [Fintype V] [DecidableEq V]

theorem k0_pos : 0 < kappa 0 := by
  simp only [kappa]; apply Real.sqrt_pos.2; apply Real.sqrt_pos.2; norm_num [a]
theorem k0_lt : kappa 0 < 1 := by
  simp only [kappa]
  rw [Real.sqrt_lt' (by norm_num), Real.sqrt_lt' (by norm_num)]; norm_num [a]
theorem k1_eq : kappa 1 = kappa 0 ^ 2 := by
  simp only [kappa]; rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
theorem k2_eq : kappa 2 = kappa 1 ^ 2 := by
  simp only [kappa]; rw [Real.sq_sqrt (by norm_num [a])]
theorem k3_eq : kappa 3 = kappa 2 ^ 2 := by simp only [kappa]

theorem kap_facts : 0 < kappa 0 ∧ kappa 0 < 1 ∧ 0 < kappa 1 ∧ kappa 1 < kappa 0 ∧
    0 < kappa 2 ∧ kappa 2 < kappa 1 ∧ 0 < kappa 3 ∧ kappa 3 < kappa 2 := by
  have h0 := k0_pos; have h1 := k0_lt
  rw [k3_eq, k2_eq, k1_eq]
  refine ⟨h0, h1, by positivity, ?_, by positivity, ?_, by positivity, ?_⟩
  · nlinarith
  · have : kappa 0 ^ 2 < 1 := by nlinarith
    nlinarith [pow_pos h0 2]
  · have h2 : kappa 0 ^ 2 < 1 := by nlinarith
    have h3 : (kappa 0 ^ 2) ^ 2 < 1 := by nlinarith [pow_pos h0 2]
    nlinarith [pow_pos h0 4]

theorem kp_facts (D : Analysis V) (u : V) : 0 < kp D u ∧ kp D u ≤ 1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, -, -⟩ := kap_facts
  unfold kp; split_ifs <;> constructor <;> linarith

/-- `κ'` of a level, as a function of the level -/
theorem kp_mono (D : Analysis V) (u v : V) (h : lvl D u ≤ lvl D v) : kp D v ≤ kp D u := by
  obtain ⟨h0, h1, h2, h3, h4, h5, -, -⟩ := kap_facts
  have hu := lvl_ge D u; have hv := lvl_ge D v
  unfold kp
  rcases (by omega : lvl D u = 1 ∨ lvl D u = 2 ∨ lvl D u = 3 ∨ lvl D u = 4) with a | a | a | a <;>
  rcases (by omega : lvl D v = 1 ∨ lvl D v = 2 ∨ lvl D v = 3 ∨ lvl D v = 4) with b | b | b | b <;>
  simp only [a, b] <;> norm_num <;> first | omega | linarith

/-- the arc threshold of level `M ≥ 2` is the square of `κ'` -/
theorem thr_sq (D : Analysis V) (u : V) (h : 2 ≤ lvl D u) :
    kappa (lvl D u - 1) = kp D u ^ 2 := by
  have hu := lvl_ge D u
  unfold kp
  rcases (by omega : lvl D u = 2 ∨ lvl D u = 3 ∨ lvl D u = 4) with a | a | a <;> simp [a, k1_eq, k2_eq, k3_eq]

theorem w_pos (D : Analysis V) (hvalid : ValidAnalysis D) {u : V} (hu : u ∈ D.A) : 0 < D.w u :=
  hvalid.1 u (Finset.mem_union_left _ hu)

theorem Bl_A (D : Analysis V) {v u : V} (hu : u ∈ Bl D v) : u ∈ D.A := by
  simp only [Bl, Finset.mem_biUnion] at hu
  obtain ⟨o, -, hu⟩ := hu
  exact ((mem_N D o v u).1 hu).1

theorem Bl_le (D : Analysis V) (hvalid : ValidAnalysis D) {v u : V} (hu : u ∈ Bl D v) :
    D.w u ≤ D.w v := by
  simp only [Bl, Finset.mem_biUnion] at hu
  obtain ⟨o, ho, hto⟩ := hu
  obtain ⟨hoO, hc⟩ := (mem_claw D v o).1 ho
  have := (hvalid.2.2.2.2.2 o hoO).2 u (by
    rw [mem_neighbors] at hto ⊢
    exact ⟨(Finset.mem_sdiff.1 hto.1).1, hto.2⟩)
  rwa [hc] at this

theorem Bl_arc (D : Analysis V) {v u : V} (hvA : v ∈ D.A) (hu : u ∈ Bl D v) :
    ∃ e ∈ arcs D, e.2.1 = u ∧ e.2.2 = v := by
  simp only [Bl, Finset.mem_biUnion] at hu
  obtain ⟨o, ho, hu⟩ := hu
  have he : (o, u, v) ∈ arcs D := by
    simp only [arcs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hvA, ho, hu⟩
  exact ⟨(o, u, v), he, rfl, rfl⟩

theorem arc_Bl (D : Analysis V) {e : V × V × V} (he : e ∈ arcs D) :
    e.2.2 ∈ D.A ∧ e.2.1 ∈ Bl D e.2.2 := by
  simp only [arcs, Finset.mem_filter, Finset.mem_univ, true_and] at he
  refine ⟨he.1, ?_⟩
  simp only [Bl, Finset.mem_biUnion]
  exact ⟨e.1, he.2.1, he.2.2⟩

/-- ratio facts from the layer of an arc -/
theorem ratio_hi (D : Analysis V) (hpar : FixedParameters D) (e : V × V × V) {k : ℕ}
    (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hL : arcLayer D e ≤ k) :
    kappa k < D.w e.2.1 / D.w e.2.2 := by
  obtain ⟨-, hth⟩ := hpar
  obtain ⟨-, -, -, h10, -, h21, -, h32⟩ := kap_facts
  unfold arcLayer at hL
  rw [hth 1 (by norm_num), hth 2 (by norm_num), hth 3 (by norm_num)] at hL
  split_ifs at hL with a b c <;> interval_cases k <;> first | omega | linarith

theorem ratio_lo (D : Analysis V) (hpar : FixedParameters D) (e : V × V × V) {k : ℕ}
    (hk2 : 2 ≤ k) (hL : k ≤ arcLayer D e) :
    D.w e.2.1 / D.w e.2.2 ≤ kappa (k - 1) := by
  obtain ⟨-, hth⟩ := hpar
  obtain ⟨-, -, -, h10, -, h21, -, h32⟩ := kap_facts
  have hk4 : k ≤ 4 := le_trans hL (arcLayer_le D e)
  unfold arcLayer at hL
  rw [hth 1 (by norm_num), hth 2 (by norm_num), hth 3 (by norm_num)] at hL
  split_ifs at hL with a b c <;> interval_cases k <;> simp only [Nat.reduceSub] <;>
    first | omega | linarith

/-- external arcs: blocker weight at most `κ'(v) κ'(u) w_v` -/
theorem ext_ratio (D : Analysis V) (hvalid : ValidAnalysis D) (hpar : FixedParameters D)
    {v u : V} (hvA : v ∈ D.A) (hu : u ∈ Bl D v)
    (hsame : ∀ e ∈ arcs D, e.2.1 = u → e.2.2 = v → lvl D u = lvl D v → lvl D v ≤ arcLayer D e) :
    D.w u ≤ kp D v * kp D u * D.w v := by
  have huA := Bl_A D hu
  have hwv := w_pos D hvalid hvA
  obtain ⟨e, he, h1, h2⟩ := Bl_arc D hvA hu
  have hM : max (lvl D u) (lvl D v) ≤ arcLayer D e := by
    by_cases hne : lvl D u = lvl D v
    · rw [hne, max_self]; exact hsame e he h1 h2 hne
    · exact layer_ge_lvl D huA hvA hne he (Or.inl ⟨h1, h2⟩)
  have hku := kp_facts D u; have hkv := kp_facts D v
  by_cases hM1 : max (lvl D u) (lvl D v) = 1
  · have hu1 : lvl D u = 1 := by have := lvl_ge D u; omega
    have hv1 : lvl D v = 1 := by have := lvl_ge D v; omega
    have : kp D u = 1 := by simp [kp, hu1]
    have : kp D v = 1 := by simp [kp, hv1]
    have := Bl_le D hvalid hu
    simp_all
  · have hr := ratio_lo D hpar e (k := max (lvl D u) (lvl D v)) (by
      have := lvl_ge D u; have := lvl_ge D v; omega) hM
    rw [h1, h2, div_le_iff₀ hwv] at hr
    rcases le_total (lvl D u) (lvl D v) with h | h
    · rw [max_eq_right h] at hr
      rw [thr_sq D v (by have := lvl_ge D u; have := lvl_ge D v; omega)] at hr
      have := kp_mono D u v h
      nlinarith [mul_nonneg (mul_nonneg hkv.1.le (sub_nonneg.2 this)) hwv.le]
    · rw [max_eq_left h] at hr
      rw [thr_sq D u (by have := lvl_ge D u; have := lvl_ge D v; omega)] at hr
      have := kp_mono D v u h
      nlinarith [mul_nonneg (mul_nonneg hku.1.le (sub_nonneg.2 this)) hwv.le]

/-- leaving a set along a reflexive-transitive path -/
theorem rtg_exit {α : Type} {r : α → α → Prop} {Q : Finset α} {a b : α}
    (h : Relation.ReflTransGen r a b) (ha : a ∈ Q) (hb : b ∉ Q) :
    ∃ y z, y ∈ Q ∧ z ∉ Q ∧ r y z := by
  induction h with
  | refl => exact absurd ha hb
  | @tail b' c _ hbc ih =>
    by_cases hb' : b' ∈ Q
    · exact ⟨b', c, hb', hb, hbc⟩
    · exact ih hb'

/-- internal arc sum -/
noncomputable def fint (D : Analysis V) (Q : Finset V) : ℝ :=
  ∑ v ∈ Q, ∑ u ∈ (Bl D v).filter (· ∈ Q), D.w u

theorem fint_insert (D : Analysis V) (hvalid : ValidAnalysis D) {Q : Finset V} {z : V}
    (hQA : Q ⊆ D.A) (hz : z ∉ Q) (hzA : z ∈ D.A) :
    fint D (insert z Q) = ∑ u ∈ (Bl D z).filter (· ∈ insert z Q), D.w u +
      (fint D Q + ∑ v ∈ Q, if z ∈ Bl D v then D.w z else 0) := by
  unfold fint
  rw [Finset.sum_insert hz, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [Finset.sum_filter, Finset.sum_filter]
  have : ∀ u ∈ Bl D v, (if u ∈ insert z Q then D.w u else 0) =
      (if u ∈ Q then D.w u else 0) + (if z = u then D.w u else 0) := by
    intro u _
    by_cases h : z = u
    · subst h; simp [hz]
    · simp [Finset.mem_insert, Ne.symm h, h]
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq]

theorem grow (D : Analysis V) (hvalid : ValidAnalysis D) (q : ℕ) (P : Finset V) (hPA : P ⊆ D.A)
    {s : V} (hs : s ∈ P) (hconn : ∀ x ∈ P, Relation.ReflTransGen (linked D q P) s x)
    (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hrat : ∀ e ∈ arcs D, e.2.1 ∈ P → e.2.2 ∈ P → arcLayer D e ≤ q →
      κ * D.w e.2.2 ≤ D.w e.2.1) :
    κ * (∑ x ∈ P, D.w x - D.w s) ≤ fint D P := by
  have hwP : ∀ x ∈ P, 0 < D.w x := fun x hx => w_pos D hvalid (hPA hx)
  have hfnn : ∀ Q ⊆ P, ∀ v ∈ Q, 0 ≤ ∑ u ∈ (Bl D v).filter (· ∈ Q), D.w u := by
    intro Q hQ v _
    exact Finset.sum_nonneg (fun u hu => (hwP u (hQ (Finset.mem_filter.1 hu).2)).le)
  have key : ∀ n : ℕ, ∃ Q ⊆ P, s ∈ Q ∧ min (n + 1) P.card ≤ Q.card ∧
      κ * (∑ x ∈ Q, D.w x - D.w s) ≤ fint D Q := by
    intro n
    induction n with
    | zero =>
      refine ⟨{s}, by simpa using hs, by simp, ?_, ?_⟩
      · simp
      · simp only [Finset.sum_singleton, sub_self, mul_zero]
        unfold fint
        exact Finset.sum_nonneg (fun v hv => hfnn {s} (by simpa using hs) v hv)
    | succ n ih =>
      obtain ⟨Q, hQP, hsQ, hcard, hbound⟩ := ih
      by_cases hQe : Q = P
      · exact ⟨Q, hQP, hsQ, by rw [hQe]; exact min_le_right _ _, hbound⟩
      obtain ⟨x, hxP, hxQ⟩ : ∃ x ∈ P, x ∉ Q := by
        by_contra hc; push Not at hc; exact hQe (Finset.Subset.antisymm hQP hc)
      obtain ⟨y, z, hyQ, hzQ, hyz⟩ := rtg_exit (hconn x hxP) hsQ hxQ
      have hzP : z ∈ P := hyz.2.1
      have hzA := hPA hzP
      have hQA : Q ⊆ D.A := hQP.trans hPA
      refine ⟨insert z Q, Finset.insert_subset hzP hQP, Finset.mem_insert_of_mem hsQ, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hzQ]; omega
      · rw [fint_insert D hvalid hQA hzQ hzA, Finset.sum_insert hzQ]
        obtain ⟨-, -, e, he, hle, hends⟩ := hyz
        have hr := hrat e he
        have hnn1 : 0 ≤ ∑ u ∈ (Bl D z).filter (· ∈ insert z Q), D.w u :=
          hfnn _ (Finset.insert_subset hzP hQP) z (Finset.mem_insert_self _ _)
        have hnn2 : ∀ v ∈ Q, 0 ≤ (if z ∈ Bl D v then D.w z else 0) := by
          intro v _; split_ifs; exact (hwP z hzP).le; exact le_refl _
        rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · -- y blocker, z head
          have hyB : y ∈ (Bl D z).filter (· ∈ insert z Q) := by
            rw [Finset.mem_filter]
            have := (arc_Bl D he).2
            rw [h1, h2] at this
            exact ⟨this, Finset.mem_insert_of_mem hyQ⟩
          have hle1 : D.w y ≤ ∑ u ∈ (Bl D z).filter (· ∈ insert z Q), D.w u :=
            Finset.single_le_sum (f := D.w) (fun u hu =>
              (hwP u ((Finset.insert_subset hzP hQP) (Finset.mem_filter.1 hu).2)).le) hyB
          have := hr (by rw [h1]; exact hQP hyQ) (by rw [h2]; exact hzP) hle
          rw [h1, h2] at this
          have h3 : 0 ≤ ∑ v ∈ Q, (if z ∈ Bl D v then D.w z else 0) := Finset.sum_nonneg hnn2
          nlinarith
        · -- z blocker of y
          have hzB : z ∈ Bl D y := by
            have := (arc_Bl D he).2
            rwa [h1, h2] at this
          have hle1 : D.w z ≤ ∑ v ∈ Q, (if z ∈ Bl D v then D.w z else 0) := by
            have := Finset.single_le_sum (f := fun v => if z ∈ Bl D v then D.w z else 0)
              hnn2 hyQ
            simpa [hzB] using this
          have hwz := hwP z hzP
          have : κ * D.w z ≤ D.w z := by nlinarith
          nlinarith
  obtain ⟨Q, hQP, -, hcard, hb⟩ := key P.card
  have : Q = P := Finset.eq_of_subset_of_card_le hQP (by omega)
  rwa [this] at hb

end NFB


open WeightedThreeSetPacking.Main
open scoped BigOperators
open Classical

namespace NFD
open L46Aux L32Main NFLay NFA NFB
variable {V : Type} [Fintype V] [DecidableEq V]

theorem blockers_eq_Bl (D : Analysis V) (v : V) : blockers D v = Bl D v := by
  ext y
  simp only [blockers, Bl, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_singleton, mem_neighbors]
  constructor
  · rintro ⟨⟨hyA, hy⟩, hyv⟩
    rcases hy with hy | ⟨o, ho, hadj⟩
    · exact ⟨y, hy, by simp [hyA, hyv]⟩
    · exact ⟨o, ho, by simp [hyA, hyv, hadj]⟩
  · rintro ⟨o, ho, h⟩
    obtain ⟨⟨hyA, hyv⟩, hy⟩ := h
    refine ⟨⟨hyA, ?_⟩, hyv⟩
    rcases hy with hy | ⟨x, hx, hadj⟩
    · subst hy; exact Or.inl ho
    · subst hx; exact Or.inr ⟨x, ho, hadj⟩

theorem lc (D : Analysis V) (hvalid : ValidAnalysis D) (hlocal : SquareLocal D s₀)
    (U : Finset V) (hUA : U ⊆ D.A) (hUs : U.card ≤ s₀) :
    ∑ v ∈ U, (∑ u ∈ (Bl D v).filter (· ∈ U), D.w u ^ 2) / D.w v ≤
      ∑ v ∈ U, exchangeSlack D v / D.w v := by
  have := tree_slack_layer_cake D hvalid s₀ hlocal U hUA hUs
  simpa [blockers_eq_Bl, Finset.filter_mem_eq_inter] using this

/-- the arc term of a vertex `v` in piece `P` of group `G` -/
noncomputable def Fv (D : Analysis V) (G P : Finset V) (v u : V) : ℝ :=
  (if u ∈ G then D.w u ^ 2 / D.w v else 0) +
  (if u ∈ P then 0 else (1 - 1 / kp D v) * (D.w u ^ 2 / D.w v)) +
  kp D u * D.w u - D.w u ^ 2 / D.w v

theorem pv (D : Analysis V) (hvalid : ValidAnalysis D) (hpar : FixedParameters D)
    (hgirth : (4 : ℕ∞) < D.graph.egirth) {v : V} (hvA : v ∈ D.A) (G P : Finset V) :
    (exchangeSlack D v / D.w v - (∑ u ∈ (Bl D v).filter (· ∈ G), D.w u ^ 2) / D.w v) +
      (1 - 1 / kp D v) * (∑ o ∈ claw D v, D.w o ^ 2 / D.w v - D.w v -
        (∑ u ∈ (Bl D v).filter (· ∉ P), D.w u ^ 2) / D.w v) +
      (∑ u ∈ Bl D v, Fv D G P v u - (c - rho (1 - kp D v)) * D.w v) ≤
    exchangeSlack D v / D.w v + separationSlack D v / D.w v -
      (∑ o ∈ claw D v, ∑ i ∈ Finset.range 3,
        (1 - D.threshold i) * mass D (neighbors D {o} (layerClass D (i+2)))) -
      (c - 3 * (1 - kp D v)) * D.w v := by
  have hw := w_pos D hvalid hvA
  have hk := kp_facts D v
  set k := kp D v with hkdef
  rw [psi_eq D hvalid hgirth hvA, credit_eq D hvalid hpar hgirth hvA]
  -- expand the Bl sums
  have eG : (∑ u ∈ (Bl D v).filter (· ∈ G), D.w u ^ 2) / D.w v =
      ∑ u ∈ Bl D v, (if u ∈ G then D.w u ^ 2 / D.w v else 0) := by
    rw [Finset.sum_div, Finset.sum_filter]
  have eP : (∑ u ∈ (Bl D v).filter (· ∉ P), D.w u ^ 2) / D.w v =
      ∑ u ∈ Bl D v, (if u ∈ P then 0 else D.w u ^ 2 / D.w v) := by
    rw [Finset.sum_div, Finset.sum_filter]
    exact Finset.sum_congr rfl (fun u _ => by by_cases h : u ∈ P <;> simp [h])
  have eF : ∑ u ∈ Bl D v, Fv D G P v u =
      ∑ u ∈ Bl D v, (if u ∈ G then D.w u ^ 2 / D.w v else 0) +
      (1 - 1 / k) * ∑ u ∈ Bl D v, (if u ∈ P then 0 else D.w u ^ 2 / D.w v) +
      ∑ u ∈ Bl D v, (kp D u * D.w u - D.w u ^ 2 / D.w v) := by
    unfold Fv
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    split_ifs <;> ring
  have eB : (∑ o ∈ claw D v, (D.w o - D.w v) ^ 2 +
      ∑ u ∈ Bl D v, (D.w v * D.w u - D.w u ^ 2)) / D.w v -
      (↑(claw D v).card * ((1 - k) * D.w v) + ∑ u ∈ Bl D v, (1 - kp D u) * D.w u) =
      ∑ o ∈ claw D v, ((D.w o - D.w v) ^ 2 / D.w v - (1 - k) * D.w v) +
      ∑ u ∈ Bl D v, (kp D u * D.w u - D.w u ^ 2 / D.w v) := by
    rw [add_div, Finset.sum_div, Finset.sum_div, Finset.sum_sub_distrib, Finset.card_eq_sum_ones,
      Nat.cast_sum, Finset.sum_mul]
    have : ∑ u ∈ Bl D v, (D.w v * D.w u - D.w u ^ 2) / D.w v - ∑ u ∈ Bl D v, (1 - kp D u) * D.w u =
        ∑ u ∈ Bl D v, (kp D u * D.w u - D.w u ^ 2 / D.w v) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      field_simp; ring
    simp only [Nat.cast_one, one_mul]
    linarith
  have amgm : ∀ o ∈ claw D v, (1 - 1 / k) * (D.w o ^ 2 / D.w v) ≤
      (D.w o - D.w v) ^ 2 / D.w v - (1 - k) * D.w v := by
    intro o _
    have hk0 := hk.1
    have key : (D.w o - D.w v) ^ 2 / D.w v - (1 - k) * D.w v - (1 - 1 / k) * (D.w o ^ 2 / D.w v) =
        (D.w o - k * D.w v) ^ 2 / (k * D.w v) := by
      field_simp; ring
    have : 0 ≤ (D.w o - k * D.w v) ^ 2 / (k * D.w v) := by positivity
    linarith
  have hsumam := Finset.sum_le_sum amgm
  rw [← Finset.mul_sum] at hsumam
  have hrho : rho (1 - k) = 3 * (1 - k) - (1 / k - 1) := by
    unfold rho; rw [show 1 - (1 - k) = k by ring]
    have : k ≠ 0 := hk.1.ne'
    field_simp
  rw [eG, eP, eF, hrho]
  have e5 : (∑ o ∈ claw D v, (D.w o - D.w v) ^ 2 + ∑ u ∈ Bl D v, (D.w v * D.w u - D.w u ^ 2)) /
      D.w v = ∑ o ∈ claw D v, ((D.w o - D.w v) ^ 2 / D.w v - (1 - k) * D.w v) +
      ∑ u ∈ Bl D v, (kp D u * D.w u - D.w u ^ 2 / D.w v) +
      (↑(claw D v).card * ((1 - k) * D.w v) + ∑ u ∈ Bl D v, (1 - kp D u) * D.w u) := by
    linarith [eB]
  rw [e5]
  have e6 : ∑ o ∈ claw D v, D.w o ^ 2 / D.w v = ∑ o ∈ claw D v, D.w o ^ 2 / D.w v := rfl
  nlinarith [hsumam]

/-- redistribution bonus: the Δ-share of an arc into a higher class of the group -/
noncomputable def bon (D : Analysis V) (G : Finset V) (pc : V → Finset V) (v u : V) : ℝ :=
  if u ∈ G ∧ u ∉ pc v ∧ lvl D v < lvl D u then D.w u ^ 2 / D.w v else 0

noncomputable def Inc (D : Analysis V) (G : Finset V) (pc : V → Finset V) (x : V) : ℝ :=
  ∑ v ∈ G, if x ∈ Bl D v ∧ x ∉ pc v ∧ lvl D v < lvl D x then D.w x ^ 2 / D.w v else 0

theorem redistribute (D : Analysis V) (G : Finset V) (pc : V → Finset V) :
    ∑ v ∈ G, ∑ u ∈ Bl D v, bon D G pc v u = ∑ x ∈ G, Inc D G pc x := by
  unfold bon Inc
  have : ∀ v ∈ G, ∑ u ∈ Bl D v, (if u ∈ G ∧ u ∉ pc v ∧ lvl D v < lvl D u then
      D.w u ^ 2 / D.w v else 0) = ∑ u ∈ G, (if u ∈ Bl D v ∧ u ∉ pc v ∧ lvl D v < lvl D u then
      D.w u ^ 2 / D.w v else 0) := by
    intro v _
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext u; simp only [Finset.mem_filter]; tauto
  rw [Finset.sum_congr rfl this, Finset.sum_comm]

theorem term_in (D : Analysis V) (G P : Finset V) (pc : V → Finset V) {x u : V}
    (hPG : P ⊆ G) (hpcx : pc x = P) (huP : u ∈ P) (hk : kp D u = kp D x) :
    Fv D G (pc x) x u - bon D G pc x u = kp D x * D.w u := by
  unfold Fv bon
  rw [hpcx]
  simp only [hPG huP, huP, if_true, not_true, false_and, and_false, if_false, hk]
  ring

theorem term_out (D : Analysis V) (hvalid : ValidAnalysis D) (G P : Finset V) (pc : V → Finset V)
    {x u : V} (hxA : x ∈ D.A) (huA : u ∈ D.A) (hpcx : pc x = P) (huP : u ∉ P)
    (hext : D.w u ≤ kp D x * kp D u * D.w x) :
    0 ≤ Fv D G (pc x) x u - bon D G pc x u := by
  have hw := w_pos D hvalid hxA
  have hkx := kp_facts D x
  have hku := kp_facts D u
  have hr : D.w u ^ 2 / D.w x ≤ kp D x * kp D u * D.w u := by
    have h := w_pos D hvalid huA
    rw [div_le_iff₀ hw]; nlinarith
  have hr0 : 0 ≤ D.w u ^ 2 / D.w x := by positivity
  have hdiv : D.w u ^ 2 / D.w x / kp D x ≤ kp D u * D.w u := by
    rw [div_le_iff₀ hkx.1]; linarith
  have hinv : (1 / kp D x - 1) * (D.w u ^ 2 / D.w x) = D.w u ^ 2 / D.w x / kp D x -
      D.w u ^ 2 / D.w x := by field_simp
  unfold Fv bon
  rw [hpcx]
  simp only [huP, if_false, not_false_eq_true, true_and]
  have h1 : 0 ≤ (1 / kp D x - 1) * (D.w u ^ 2 / D.w x) := by
    apply mul_nonneg _ hr0
    rw [sub_nonneg, le_div_iff₀ hkx.1]; linarith [hkx.2]
  split_ifs with h2 h3 h3 <;> first | (exfalso; tauto) | nlinarith

theorem rho_zero : rho (1 - 1) = 0 := by unfold rho; norm_num

/-- Table 2 numerics in the form used for a piece of class `q` -/
theorem nums (q : ℕ) (hq1 : 1 ≤ q) (hq3 : q ≤ 3) (α : ℝ)
    (hα : α = if q = 1 then 1 else if q = 2 then kappa 0 else kappa 1) :
    c - rho (1 - α) < 6 / 7 * (α * kappa q) ∧
    (2 ≤ q → kappa q = α ^ 4 ∧ kappa (q - 1) = α ^ 2 ∧
      c - rho (1 - α) < α * α ^ 4 - (1 / α - 1) * (α ^ 4) ^ 2) := by
  obtain ⟨t1, t2, t3, t4, t5⟩ := table_2_thiery_coefficients
  have h0 := k0_pos
  have h1pos : 0 < kappa 1 := by rw [k1_eq]; positivity
  interval_cases q
  · simp only [if_true] at hα; subst hα
    rw [rho_zero, k1_eq]
    refine ⟨by linarith, fun h => absurd h (by norm_num)⟩
  · simp only [show (2:ℕ) ≠ 1 by norm_num, if_false, if_true] at hα; subst hα
    have e2 : kappa 2 = kappa 0 ^ 4 := by rw [k2_eq, k1_eq]; ring
    refine ⟨by rw [e2]; nlinarith, fun _ => ⟨e2, by simp [k1_eq], ?_⟩⟩
    have : kappa 0 * kappa 0 ^ 4 - (1 / kappa 0 - 1) * (kappa 0 ^ 4) ^ 2 =
        kappa 0 ^ 5 * (1 - kappa 0 ^ 2 * (1 - kappa 0)) := by field_simp; try ring
    rw [this]; linarith
  · simp only [show (3:ℕ) ≠ 1 by norm_num, show (3:ℕ) ≠ 2 by norm_num, if_false] at hα; subst hα
    have e3 : kappa 3 = kappa 1 ^ 4 := by rw [k3_eq, k2_eq]; ring
    refine ⟨by rw [e3]; nlinarith, fun _ => ⟨e3, by simp [k2_eq], ?_⟩⟩
    have : kappa 1 * kappa 1 ^ 4 - (1 / kappa 1 - 1) * (kappa 1 ^ 4) ^ 2 =
        kappa 1 ^ 5 * (1 - kappa 1 ^ 2 * (1 - kappa 1)) := by field_simp; try ring
    rw [this]; linarith

/-- concavity of `h(r) = α r - (1/α - 1) r²` on `[α⁴, α²]` -/
theorem h_lower (α r m : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hr1 : α ^ 4 ≤ r) (hr2 : r ≤ α ^ 2)
    (hm1 : m < α * α ^ 4 - (1 / α - 1) * (α ^ 4) ^ 2) (hm2 : m < α ^ 4) :
    m ≤ α * r - (1 / α - 1) * r ^ 2 := by
  have hb : 0 ≤ 1 / α - 1 := by rw [sub_nonneg, le_div_iff₀ hα0]; linarith
  have hgap : 0 < α ^ 2 - α ^ 4 := by
    have : α ^ 4 < α ^ 2 := pow_lt_pow_right_of_lt_one₀ hα0 hα1 (by norm_num)
    linarith
  have h2 : α * α ^ 2 - (1 / α - 1) * (α ^ 2) ^ 2 = α ^ 4 := by field_simp; ring
  have key : (α * r - (1 / α - 1) * r ^ 2) * (α ^ 2 - α ^ 4) =
      (α * α ^ 4 - (1 / α - 1) * (α ^ 4) ^ 2) * (α ^ 2 - r) +
      (α * α ^ 2 - (1 / α - 1) * (α ^ 2) ^ 2) * (r - α ^ 4) +
      (1 / α - 1) * ((r - α ^ 4) * (α ^ 2 - r)) * (α ^ 2 - α ^ 4) := by ring
  rw [h2] at key
  have p1 : 0 ≤ (1 / α - 1) * ((r - α ^ 4) * (α ^ 2 - r)) * (α ^ 2 - α ^ 4) :=
    mul_nonneg (mul_nonneg hb (mul_nonneg (by linarith) (by linarith))) hgap.le
  have p2 : m * (α ^ 2 - r) ≤ (α * α ^ 4 - (1 / α - 1) * (α ^ 4) ^ 2) * (α ^ 2 - r) :=
    mul_le_mul_of_nonneg_right hm1.le (by linarith)
  have p3 : m * (r - α ^ 4) ≤ α ^ 4 * (r - α ^ 4) := mul_le_mul_of_nonneg_right hm2.le (by linarith)
  have : m * (α ^ 2 - α ^ 4) ≤ (α * r - (1 / α - 1) * r ^ 2) * (α ^ 2 - α ^ 4) := by nlinarith
  exact le_of_mul_le_mul_right this hgap

set_option maxHeartbeats 1000000 in
theorem piece_bound (D : Analysis V) (hvalid : ValidAnalysis D) (hpar : FixedParameters D)
    (G P : Finset V) (q : ℕ) (hP : NonfinalPiece D G P q) (hGA : G ⊆ D.A)
    (pc : V → Finset V) (hpcP : ∀ x ∈ P, pc x = P)
    (hsep : ∀ v ∈ G, ∀ x ∈ P, x ∈ pc v → v ∈ P) :
    0 ≤ ∑ x ∈ P, (∑ u ∈ Bl D x, (Fv D G (pc x) x u - bon D G pc x u) + Inc D G pc x -
        (c - rho (1 - kp D x)) * D.w x) := by
  obtain ⟨hne, hPG, hq1, hq3, hPS, hconn, harc, hkind⟩ := hP
  have hPA : P ⊆ D.A := hPG.trans hGA
  have hlv : ∀ x ∈ P, lvl D x = q := fun x hx =>
    ((mem_layerClass D x hq1 (by omega)).1 (hPS hx)).2
  obtain ⟨x0, hx0⟩ := hne
  set α := kp D x0 with hαdef
  have hkp : ∀ x ∈ P, kp D x = α := by
    intro x hx; simp only [hαdef, kp, hlv x hx, hlv x0 hx0]
  have hαv : α = if q = 1 then 1 else if q = 2 then kappa 0 else kappa 1 := by
    simp only [hαdef, kp, hlv x0 hx0]
    rcases (by omega : q = 1 ∨ q = 2 ∨ q = 3) with h | h | h <;> simp [h]
  have hα := kp_facts D x0
  rw [← hαdef] at hα
  obtain ⟨hN1, hN2⟩ := nums q hq1 hq3 α hαv
  have hwP : ∀ x ∈ P, 0 < D.w x := fun x hx => w_pos D hvalid (hPA hx)
  have hwG : ∀ x ∈ G, 0 < D.w x := fun x hx => w_pos D hvalid (hGA hx)
  obtain ⟨-, -, -, -, -, -, -, -⟩ := kap_facts
  have hkq : 0 < kappa q ∧ kappa q ≤ 1 := by
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := kap_facts
    interval_cases q <;> constructor <;> linarith
  -- term bounds
  have hout : ∀ x ∈ P, ∀ u ∈ Bl D x, u ∉ P → 0 ≤ Fv D G (pc x) x u - bon D G pc x u := by
    intro x hx u hu huP
    refine term_out D hvalid G P pc (hPA hx) (Bl_A D hu) (hpcP x hx) huP ?_
    refine ext_ratio D hvalid hpar (hPA hx) hu ?_
    intro e he h1 h2 hl
    rw [hlv x hx]
    refine harc e he (by rw [h2]; exact hx) ?_ (by rw [h1]; exact huP)
    rw [h1]
    exact (mem_layerClass D u hq1 (by omega)).2 ⟨Bl_A D hu, hl.trans (hlv x hx)⟩
  have hin : ∀ x ∈ P, ∀ u ∈ Bl D x, u ∈ P → Fv D G (pc x) x u - bon D G pc x u = α * D.w u := by
    intro x hx u _ huP
    rw [term_in D G P pc hPG (hpcP x hx) huP (by rw [hkp u huP, hkp x hx]), hkp x hx]
  set g : V → V → ℝ := fun x u => if u ∈ P then α * D.w u else 0 with hg
  have hgle : ∀ x ∈ P, ∀ u ∈ Bl D x, 0 ≤ Fv D G (pc x) x u - bon D G pc x u - g x u := by
    intro x hx u hu
    by_cases huP : u ∈ P
    · rw [hin x hx u hu huP]; simp [hg, huP]
    · simp only [hg, huP, if_false, sub_zero]; exact hout x hx u hu huP
  have hfint : α * fint D P = ∑ x ∈ P, ∑ u ∈ Bl D x, g x u := by
    unfold fint; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum, Finset.sum_filter]
  have hsplit : ∑ x ∈ P, ∑ u ∈ Bl D x, (Fv D G (pc x) x u - bon D G pc x u) =
      α * fint D P + ∑ x ∈ P, ∑ u ∈ Bl D x, (Fv D G (pc x) x u - bon D G pc x u - g x u) := by
    rw [hfint, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun u _ => by ring)
  have hrest : 0 ≤ ∑ x ∈ P, ∑ u ∈ Bl D x, (Fv D G (pc x) x u - bon D G pc x u - g x u) :=
    Finset.sum_nonneg (fun x hx => Finset.sum_nonneg (fun u hu => hgle x hx u hu))
  have hIncnn : ∀ x, 0 ≤ Inc D G pc x := by
    intro x; unfold Inc
    refine Finset.sum_nonneg (fun v hv => ?_)
    split_ifs
    · exact div_nonneg (sq_nonneg _) (hwG v hv).le
    · exact le_refl _
  have hIncsum : 0 ≤ ∑ x ∈ P, Inc D G pc x := Finset.sum_nonneg (fun x _ => hIncnn x)
  have hrhs : ∑ x ∈ P, (c - rho (1 - kp D x)) * D.w x = (c - rho (1 - α)) * ∑ x ∈ P, D.w x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x hx => by rw [hkp x hx])
  have hexp : ∑ x ∈ P, (∑ u ∈ Bl D x, (Fv D G (pc x) x u - bon D G pc x u) + Inc D G pc x -
      (c - rho (1 - kp D x)) * D.w x) =
      α * fint D P + ∑ x ∈ P, ∑ u ∈ Bl D x, (Fv D G (pc x) x u - bon D G pc x u - g x u) +
      ∑ x ∈ P, Inc D G pc x - (c - rho (1 - α)) * ∑ x ∈ P, D.w x := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsplit, hrhs]
  rw [hexp]
  -- growth bound from a root vertex
  have hgrow : ∀ s ∈ P, kappa q * (∑ x ∈ P, D.w x - D.w s) ≤ fint D P := by
    intro s hs
    refine grow D hvalid q P hPA hs (fun x hx => hconn s hs x hx) (kappa q) hkq.1.le hkq.2 ?_
    intro e he h1 h2 hL
    have := ratio_hi D hpar e hq1 hq3 hL
    rw [lt_div_iff₀ (hwP _ h2)] at this
    linarith
  have hsumw : ∀ s ∈ P, D.w s ≤ ∑ x ∈ P, D.w x :=
    fun s hs => Finset.single_le_sum (fun x hx => (hwP x hx).le) hs
  rcases hkind with hbig | ⟨e, he, heL, p, hp1, hpq, hcase⟩
  · -- root piece
    obtain ⟨s, hs, hsmin⟩ := Finset.exists_min_image P D.w ⟨x0, hx0⟩
    have hcard : (P.card : ℝ) * D.w s ≤ ∑ x ∈ P, D.w x := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun x hx => hsmin x hx)
    have h7 : (7 : ℝ) ≤ P.card := by exact_mod_cast hbig
    have hws := hwP s hs
    have hs7 : 7 * D.w s ≤ ∑ x ∈ P, D.w x := by nlinarith
    have hg := hgrow s hs
    have hgα : α * (kappa q * (∑ x ∈ P, D.w x - D.w s)) ≤ α * fint D P :=
      mul_le_mul_of_nonneg_left hg hα.1.le
    have hW : 0 ≤ ∑ x ∈ P, D.w x := le_trans hws.le (hsumw s hs)
    have hpos : 0 ≤ α * kappa q := by nlinarith [hα.1, hkq.1]
    have : (c - rho (1 - α)) * ∑ x ∈ P, D.w x ≤ α * (kappa q * (∑ x ∈ P, D.w x - D.w s)) := by
      have e1 : (c - rho (1 - α)) * ∑ x ∈ P, D.w x ≤ 6 / 7 * (α * kappa q) * ∑ x ∈ P, D.w x :=
        mul_le_mul_of_nonneg_right hN1.le hW
      nlinarith
    linarith
  · have hq2 : 2 ≤ q := by omega
    obtain ⟨e4, e2, hν⟩ := hN2 hq2
    have hα1 : α < 1 := by
      rw [hαv]; obtain ⟨a0, a1, a2, a3, -⟩ := kap_facts
      rcases (by omega : q = 2 ∨ q = 3) with h | h <;> simp [h] <;> linarith
    have hα5 : c - rho (1 - α) < α * kappa q := by
      have : 0 < α * kappa q := mul_pos hα.1 hkq.1
      linarith
    have hα4 : α * kappa q ≤ α ^ 4 := by rw [e4]; nlinarith [pow_pos hα.1 4]
    rcases hcase with ⟨hsP, htG, htp⟩ | ⟨hsP, htG, htp⟩
    · -- case 1: the head lies in the pendant
      set s := e.2.2 with hsdef
      set t := e.2.1 with htdef
      have htB : t ∈ Bl D s := (arc_Bl D he).2
      have htGP := Finset.mem_sdiff.1 htG
      have hlt : lvl D t = p := ((mem_layerClass D t hp1 (by omega)).1 htp).2
      have hls := hlv s hsP
      have hws := hwP s hsP
      have hwt := hwG t htGP.1
      have hT3 : Fv D G (pc s) s t - bon D G pc s t - g s t =
          kp D t * D.w t - (1 / α - 1) * (D.w t ^ 2 / D.w s) := by
        unfold Fv bon
        rw [hpcP s hsP, hkp s hsP]
        simp only [hg, htGP.1, htGP.2, if_true, if_false, not_false_eq_true, true_and]
        rw [if_neg (by omega)]
        ring
      have hkt : α ≤ kp D t := by
        rw [← hkp s hsP]; exact kp_mono D t s (by omega)
      have hsingle : kp D t * D.w t - (1 / α - 1) * (D.w t ^ 2 / D.w s) ≤
          ∑ x ∈ P, ∑ u ∈ Bl D x, (Fv D G (pc x) x u - bon D G pc x u - g x u) := by
        rw [← hT3]
        calc Fv D G (pc s) s t - bon D G pc s t - g s t
            ≤ ∑ u ∈ Bl D s, (Fv D G (pc s) s u - bon D G pc s u - g s u) :=
              Finset.single_le_sum (fun u hu => hgle s hsP u hu) htB
          _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ u ∈ Bl D x,
                (Fv D G (pc x) x u - bon D G pc x u - g x u))
              (fun x hx => Finset.sum_nonneg (fun u hu => hgle x hx u hu)) hsP
      -- ratio of the bridge
      have hr1 := ratio_hi D hpar e hq1 hq3 (le_of_eq heL)
      have hr2 := ratio_lo D hpar e hq2 (ge_of_eq heL)
      rw [← htdef, ← hsdef] at hr1 hr2
      rw [e4] at hr1; rw [e2] at hr2
      set r := D.w t / D.w s with hrdef
      have hwtr : D.w t = r * D.w s := by rw [hrdef]; field_simp
      have hhr := h_lower α r (c - rho (1 - α)) hα.1 hα1 hr1.le hr2 hν
        (by rw [← e4]; linarith)
      have hX : (c - rho (1 - α)) * D.w s ≤
          kp D t * D.w t - (1 / α - 1) * (D.w t ^ 2 / D.w s) := by
        have e5 : D.w t ^ 2 / D.w s = r * D.w t := by rw [hwtr]; field_simp
        rw [e5]
        have : α * D.w t ≤ kp D t * D.w t := mul_le_mul_of_nonneg_right hkt hwt.le
        have e6 : α * D.w t - (1 / α - 1) * (r * D.w t) =
            (α * r - (1 / α - 1) * r ^ 2) * D.w s := by rw [hwtr]; ring
        nlinarith [mul_le_mul_of_nonneg_right hhr hws.le]
      have hg := hgrow s hsP
      have hgα : α * (kappa q * (∑ x ∈ P, D.w x - D.w s)) ≤ α * fint D P :=
        mul_le_mul_of_nonneg_left hg hα.1.le
      have hWs : 0 ≤ ∑ x ∈ P, D.w x - D.w s := by linarith [hsumw s hsP]
      have : (c - rho (1 - α)) * (∑ x ∈ P, D.w x - D.w s) ≤
          α * (kappa q * (∑ x ∈ P, D.w x - D.w s)) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hα5.le hWs
      have hsp : (c - rho (1 - α)) * ∑ x ∈ P, D.w x = (c - rho (1 - α)) * (∑ x ∈ P, D.w x - D.w s)
          + (c - rho (1 - α)) * D.w s := by ring
      linarith
    · -- case 2: the bridge blocker lies in the pendant
      set s := e.2.1 with hsdef
      set t := e.2.2 with htdef
      have hsB : s ∈ Bl D t := (arc_Bl D he).2
      have htGP := Finset.mem_sdiff.1 htG
      have hlt : lvl D t = p := ((mem_layerClass D t hp1 (by omega)).1 htp).2
      have hls := hlv s hsP
      have hws := hwP s hsP
      have hwt := hwG t htGP.1
      have hspc : s ∉ pc t := fun h => htGP.2 (hsep t htGP.1 s hsP h)
      have hInc : D.w s ^ 2 / D.w t ≤ Inc D G pc s := by
        unfold Inc
        have := Finset.single_le_sum (f := fun v => if s ∈ Bl D v ∧ s ∉ pc v ∧ lvl D v < lvl D s
          then D.w s ^ 2 / D.w v else 0) (fun v hv => by
            split_ifs
            · exact div_nonneg (sq_nonneg _) (hwG v hv).le
            · exact le_refl _) htGP.1
        simpa [hsB, hspc, show lvl D t < lvl D s by omega] using this
      have hIncP : Inc D G pc s ≤ ∑ x ∈ P, Inc D G pc x :=
        Finset.single_le_sum (fun x _ => hIncnn x) hsP
      have hr1 := ratio_hi D hpar e hq1 hq3 (le_of_eq heL)
      rw [← htdef, ← hsdef, lt_div_iff₀ hwt] at hr1
      have hbon : kappa q * D.w s ≤ D.w s ^ 2 / D.w t := by
        rw [le_div_iff₀ hwt]; nlinarith
      have hg := hgrow s hsP
      have hgα : α * (kappa q * (∑ x ∈ P, D.w x - D.w s)) ≤ α * fint D P :=
        mul_le_mul_of_nonneg_left hg hα.1.le
      have hWs : 0 ≤ ∑ x ∈ P, D.w x - D.w s := by linarith [hsumw s hsP]
      have : (c - rho (1 - α)) * (∑ x ∈ P, D.w x - D.w s) ≤
          α * (kappa q * (∑ x ∈ P, D.w x - D.w s)) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hα5.le hWs
      have hkq4 : c - rho (1 - α) ≤ kappa q := by rw [e4]; linarith
      have : (c - rho (1 - α)) * D.w s ≤ kappa q * D.w s := mul_le_mul_of_nonneg_right hkq4 hws.le
      have hsp : (c - rho (1 - α)) * ∑ x ∈ P, D.w x = (c - rho (1 - α)) * (∑ x ∈ P, D.w x - D.w s)
          + (c - rho (1 - α)) * D.w s := by ring
      linarith

set_option maxHeartbeats 2000000 in
theorem group_main (D : Analysis V) (hvalid : ValidAnalysis D) (hpar : FixedParameters D)
    (hgirth : (4 : ℕ∞) < D.graph.egirth) (hlocal : SquareLocal D s₀)
    (G : Finset V) (hG : NonfinalGroup D G) :
    slackSum D G ≥ layerCredit D G + c * mass D (G ∩ layerClass D 1) +
      (c - 3 * (1 - kappa 0)) * mass D (G ∩ layerClass D 2) +
      (c - 3 * (1 - kappa 1)) * mass D (G ∩ layerClass D 3) := by
  obtain ⟨hGs, pieces, hcov, hdisj, hpcs⟩ := hG
  have hPG : ∀ P ∈ pieces, P ⊆ G := fun P hP => by
    obtain ⟨q, hq⟩ := hpcs P hP; exact hq.2.1
  have hlvP : ∀ P ∈ pieces, ∀ x ∈ P, x ∈ D.A ∧ lvl D x ≤ 3 := by
    intro P hP x hx
    obtain ⟨q, hq⟩ := hpcs P hP
    obtain ⟨-, -, hq1, hq3, hPS, -⟩ := hq
    have := (mem_layerClass D x hq1 (by omega)).1 (hPS hx)
    exact ⟨this.1, by omega⟩
  have hGA : G ⊆ D.A := by
    intro v hv; obtain ⟨P, hP, hvP⟩ := hcov v hv; exact (hlvP P hP v hvP).1
  have hGl : ∀ v ∈ G, lvl D v ≤ 3 := by
    intro v hv; obtain ⟨P, hP, hvP⟩ := hcov v hv; exact (hlvP P hP v hvP).2
  set pc : V → Finset V := fun v => if h : ∃ P ∈ pieces, v ∈ P then h.choose else ∅ with hpcdef
  have hpc : ∀ v ∈ G, pc v ∈ pieces ∧ v ∈ pc v := by
    intro v hv
    have h := hcov v hv
    simp only [hpcdef, dif_pos h]
    exact h.choose_spec
  have huniq : ∀ P ∈ pieces, ∀ v ∈ P, pc v = P := by
    intro P hP v hvP
    obtain ⟨h1, h2⟩ := hpc v (hPG P hP hvP)
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj _ h1 P hP hne) h2 hvP
  have hGeq : G = pieces.biUnion id := by
    ext v; simp only [Finset.mem_biUnion, id]
    constructor
    · intro hv; exact hcov v hv
    · rintro ⟨P, hP, hvP⟩; exact hPG P hP hvP
  have hpd : (pieces : Set (Finset V)).PairwiseDisjoint id :=
    fun P hP P' hP' hne => hdisj P hP P' hP' hne
  have hsumP : ∀ f : V → ℝ, ∑ v ∈ G, f v = ∑ P ∈ pieces, ∑ v ∈ P, f v := by
    intro f; conv_lhs => rw [hGeq]
    rw [Finset.sum_biUnion hpd]; rfl
  -- coefficient rewriting
  have hmass : ∀ q, 1 ≤ q → q ≤ 4 → mass D (G ∩ layerClass D q) =
      ∑ v ∈ G, if lvl D v = q then D.w v else 0 := by
    intro q hq1 hq4
    unfold mass
    rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    have := mem_layerClass D v hq1 hq4
    simp only [this, hGA hv, true_and]
  have hcoef : c * mass D (G ∩ layerClass D 1) +
      (c - 3 * (1 - kappa 0)) * mass D (G ∩ layerClass D 2) +
      (c - 3 * (1 - kappa 1)) * mass D (G ∩ layerClass D 3) =
      ∑ v ∈ G, (c - 3 * (1 - kp D v)) * D.w v := by
    rw [hmass 1 (by norm_num) (by norm_num), hmass 2 (by norm_num) (by norm_num),
      hmass 3 (by norm_num) (by norm_num), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    have h1 := lvl_ge D v; have h3 := hGl v hv
    unfold kp
    rcases (by omega : lvl D v = 1 ∨ lvl D v = 2 ∨ lvl D v = 3) with h | h | h <;> simp [h]
  -- main chain
  have hpv : ∀ v ∈ G,
      (exchangeSlack D v / D.w v - (∑ u ∈ (Bl D v).filter (· ∈ G), D.w u ^ 2) / D.w v) +
      (1 - 1 / kp D v) * (∑ o ∈ claw D v, D.w o ^ 2 / D.w v - D.w v -
        (∑ u ∈ (Bl D v).filter (· ∉ pc v), D.w u ^ 2) / D.w v) +
      (∑ u ∈ Bl D v, Fv D G (pc v) v u - (c - rho (1 - kp D v)) * D.w v) ≤
      exchangeSlack D v / D.w v + separationSlack D v / D.w v -
      (∑ o ∈ claw D v, ∑ i ∈ Finset.range 3,
        (1 - D.threshold i) * mass D (neighbors D {o} (layerClass D (i+2)))) -
      (c - 3 * (1 - kp D v)) * D.w v :=
    fun v hv => pv D hvalid hpar hgirth (hGA hv) G (pc v)
  -- (A) group layer cake
  have hA : 0 ≤ ∑ v ∈ G, (exchangeSlack D v / D.w v -
      (∑ u ∈ (Bl D v).filter (· ∈ G), D.w u ^ 2) / D.w v) := by
    rw [Finset.sum_sub_distrib]; linarith [lc D hvalid hlocal G hGA hGs]
  -- (B) piece layer cakes
  have hB : 0 ≤ ∑ v ∈ G, (1 - 1 / kp D v) * (∑ o ∈ claw D v, D.w o ^ 2 / D.w v - D.w v -
        (∑ u ∈ (Bl D v).filter (· ∉ pc v), D.w u ^ 2) / D.w v) := by
    rw [hsumP]
    refine Finset.sum_nonneg (fun P hP => ?_)
    obtain ⟨q, hq⟩ := hpcs P hP
    obtain ⟨⟨x0, hx0⟩, -, hq1, hq3, hPS, -⟩ := hq
    have hlv : ∀ x ∈ P, lvl D x = q := fun x hx =>
      ((mem_layerClass D x hq1 (by omega)).1 (hPS hx)).2
    have hkc : ∀ x ∈ P, kp D x = kp D x0 := by
      intro x hx; simp only [kp, hlv x hx, hlv x0 hx0]
    have hPA : P ⊆ D.A := fun x hx => (hlvP P hP x hx).1
    have hPs : P.card ≤ s₀ := (Finset.card_le_card (hPG P hP)).trans hGs
    have hlcP := lc D hvalid hlocal P hPA hPs
    have hX : ∑ v ∈ P, (∑ o ∈ claw D v, D.w o ^ 2 / D.w v - D.w v -
        (∑ u ∈ (Bl D v).filter (· ∉ pc v), D.w u ^ 2) / D.w v) ≤ 0 := by
      have heq : ∀ v ∈ P, ∑ o ∈ claw D v, D.w o ^ 2 / D.w v - D.w v -
          (∑ u ∈ (Bl D v).filter (· ∉ pc v), D.w u ^ 2) / D.w v =
          (∑ u ∈ (Bl D v).filter (· ∈ P), D.w u ^ 2) / D.w v - exchangeSlack D v / D.w v := by
        intro v hv
        have hw := w_pos D hvalid (hPA hv)
        rw [huniq P hP v hv, exch_eq, ← Finset.sum_div,
          ← Finset.sum_filter_add_sum_filter_not (Bl D v) (· ∈ P)]
        field_simp; ring
      rw [Finset.sum_congr rfl heq, Finset.sum_sub_distrib]; linarith
    have hk := kp_facts D x0
    have hneg : 1 - 1 / kp D x0 ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hk.1]; linarith [hk.2]
    rw [Finset.sum_congr rfl (fun x hx => by rw [hkc x hx]), ← Finset.mul_sum]
    exact mul_nonneg_of_nonpos_of_nonpos hneg hX
  -- (C) arc terms
  have hC : 0 ≤ ∑ v ∈ G, (∑ u ∈ Bl D v, Fv D G (pc v) v u - (c - rho (1 - kp D v)) * D.w v) := by
    have hred := redistribute D G pc
    have e1 : ∑ v ∈ G, (∑ u ∈ Bl D v, Fv D G (pc v) v u - (c - rho (1 - kp D v)) * D.w v) =
        ∑ v ∈ G, (∑ u ∈ Bl D v, (Fv D G (pc v) v u - bon D G pc v u) + Inc D G pc v -
          (c - rho (1 - kp D v)) * D.w v) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← hred,
        ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Finset.sum_sub_distrib]; ring
    rw [e1, hsumP]
    refine Finset.sum_nonneg (fun P hP => ?_)
    obtain ⟨q, hq⟩ := hpcs P hP
    refine piece_bound D hvalid hpar G P q hq hGA pc (huniq P hP) ?_
    intro v hv x hxP hxv
    obtain ⟨h1, h2⟩ := hpc v hv
    have : pc v = P := by
      by_contra hne
      exact Finset.disjoint_left.1 (hdisj _ h1 P hP hne) hxv hxP
    rw [← this]; exact h2
  have htot := Finset.sum_le_sum hpv
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at htot
  have e2 : slackSum D G = ∑ v ∈ G, (exchangeSlack D v / D.w v + separationSlack D v / D.w v) := rfl
  have e3 : layerCredit D G = ∑ v ∈ G, ∑ o ∈ claw D v, ∑ i ∈ Finset.range 3,
      (1 - D.threshold i) * mass D (neighbors D {o} (layerClass D (i+2))) := rfl
  have hR : ∑ v ∈ G, (exchangeSlack D v / D.w v + separationSlack D v / D.w v -
      (∑ o ∈ claw D v, ∑ i ∈ Finset.range 3,
        (1 - D.threshold i) * mass D (neighbors D {o} (layerClass D (i+2)))) -
      (c - 3 * (1 - kp D v)) * D.w v) =
      slackSum D G - layerCredit D G - ∑ v ∈ G, (c - 3 * (1 - kp D v)) * D.w v := by
    rw [e2, e3, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  rw [hR] at htot
  linarith [hcoef]

end NFD


open WeightedThreeSetPacking.Main
open scoped BigOperators

theorem solution {V : Type} [Fintype V] [DecidableEq V] (D : Analysis V)
    (hvalid : ValidAnalysis D) (hparameters : FixedParameters D)
    (hgirth : (4 : ℕ∞) < D.graph.egirth) (hlocal : SquareLocal D s₀)
    (G : Finset V) (hG : NonfinalGroup D G) :
    slackSum D G ≥ layerCredit D G + c * mass D (G ∩ layerClass D 1) +
      (c - 3 * (1 - kappa 0)) * mass D (G ∩ layerClass D 2) +
      (c - 3 * (1 - kappa 1)) * mass D (G ∩ layerClass D 3) :=
  NFD.group_main D hvalid hparameters hgirth hlocal G hG
