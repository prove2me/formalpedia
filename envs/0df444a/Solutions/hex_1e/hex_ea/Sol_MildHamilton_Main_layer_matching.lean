-- Prove2me | solution 1 for MildHamilton.Main.layer_matching
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:33:51.054985+00:00
-- url     : https://prove2.me/submissions/86b62712-c3a1-40b7-a6c8-4966c55dbd9d

import Mathlib
import Definitions.hex_69.hex_7e.Def_MildHamilton_Main_Spectral
import Definitions.hex_8b.hex_99.Def_MildHamilton_Main_Assembly
import Definitions.hex_03.hex_19.Def_ExplicitExpanders_Attach_IsNDLambda
import Theorems.hex_72.hex_e9.Thm_MildHamilton_Main_lemma_5_1

open MildHamilton.Main
open Classical

namespace MHx_LMb

theorem card_sub {W : Type*} (S Q : Finset W) [DecidablePred (· ∈ Q)] (h : S ⊆ Q) :
    (S.subtype (· ∈ Q)).card = S.card := by
  rw [Finset.card_subtype, Finset.filter_true_of_mem h]

theorem disj_sub {W : Type*} (A B Q : Finset W) [DecidablePred (· ∈ Q)] (h : Disjoint A B) :
    Disjoint (A.subtype (· ∈ Q)) (B.subtype (· ∈ Q)) := by
  rw [Finset.disjoint_left]; intro a ha hb
  rw [Finset.mem_subtype] at ha hb
  exact Finset.disjoint_left.mp h ha hb

/-- Neighbour counts in a pulled-back graph on a subtype. -/
theorem nbr_comap {V : Type*} (F : SimpleGraph V) (Q A : Finset V) [DecidablePred (· ∈ Q)]
    (hA : A ⊆ Q) (x : {v // v ∈ Q}) :
    nbrCount (F.comap Subtype.val) x (A.subtype (· ∈ Q)) = nbrCount F x.1 A := by
  unfold nbrCount
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext w
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_subtype, SimpleGraph.comap_adj,
    Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨u, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨w, hA h1⟩, ⟨h1, h2⟩, rfl⟩

theorem bip_adj {V : Type*} (G : SimpleGraph V) (X Y : Finset V) (u v : V) :
    (bipGraph G X Y).Adj u v ↔ G.Adj u v ∧ ((u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)) := Iff.rfl

theorem nbr_bip1 {V : Type*} (G : SimpleGraph V) (P1 P2 A : Finset V) (x : V) (hx : x ∈ P1)
    (hA : A ⊆ P2) : nbrCount (bipGraph G P1 P2) x A = nbrCount G x A := by
  unfold nbrCount
  congr 1
  apply Finset.filter_congr
  intro w hw
  simp only [bipGraph]
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, Or.inl ⟨hx, hA hw⟩⟩

theorem nbr_bip2 {V : Type*} (G : SimpleGraph V) (P1 P2 A : Finset V) (x : V) (hx : x ∈ P2)
    (hA : A ⊆ P1) : nbrCount (bipGraph G P1 P2) x A = nbrCount G x A := by
  unfold nbrCount
  congr 1
  apply Finset.filter_congr
  intro w hw
  simp only [bipGraph]
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, Or.inr ⟨hx, hA hw⟩⟩

theorem nbr_bip_all1 {V : Type*} [DecidableEq V] (G : SimpleGraph V) (P1 P2 : Finset V) (x : V)
    (hx : x ∈ P1) (hd : Disjoint P1 P2) :
    nbrCount (bipGraph G P1 P2) x (P1 ∪ P2) = nbrCount G x P2 := by
  unfold nbrCount
  have hx2 : x ∉ P2 := Finset.disjoint_left.mp hd hx
  have : ((P1 ∪ P2).filter fun w => (bipGraph G P1 P2).Adj x w) = P2.filter fun w => G.Adj x w := by
    ext w
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_union, bip_adj]
    constructor
    · rintro ⟨_, h, h' | h'⟩
      · exact ⟨h'.2, h⟩
      · exact absurd h'.1 hx2
    · rintro ⟨hw, h⟩; exact ⟨Or.inr hw, h, Or.inl ⟨hx, hw⟩⟩
  rw [this]

theorem nbr_bip_all2 {V : Type*} [DecidableEq V] (G : SimpleGraph V) (P1 P2 : Finset V) (x : V)
    (hx : x ∈ P2) (hd : Disjoint P1 P2) :
    nbrCount (bipGraph G P1 P2) x (P1 ∪ P2) = nbrCount G x P1 := by
  unfold nbrCount
  have hx1 : x ∉ P1 := fun h => Finset.disjoint_left.mp hd h hx
  have : ((P1 ∪ P2).filter fun w => (bipGraph G P1 P2).Adj x w) = P1.filter fun w => G.Adj x w := by
    ext w
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_union, bip_adj]
    constructor
    · rintro ⟨_, h, h' | h'⟩
      · exact absurd h'.1 hx1
      · exact ⟨h'.2, h⟩
    · rintro ⟨hw, h⟩; exact ⟨Or.inl hw, h, Or.inr ⟨hx, hw⟩⟩
  rw [this]

/-- Degree in a pulled-back graph along an embedding. -/
theorem degree_comap {U V : Type*} [Fintype U] (F : SimpleGraph V) (e : U ↪ V) (v : U) :
    (F.comap e).degree v = nbrCount F (e v) (Finset.univ.map e) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  unfold nbrCount
  rw [← Finset.card_map e]
  congr 1
  ext w
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.comap_adj]
  constructor
  · rintro ⟨u, h, rfl⟩; exact ⟨⟨u, rfl⟩, h⟩
  · rintro ⟨⟨u, rfl⟩, h⟩; exact ⟨u, h, rfl⟩

/-- Cut density on `Q` transfers to the pulled-back graph on a type embedded onto `Q`. -/
theorem cut_comap {U V : Type*} [Fintype U] (F : SimpleGraph V) (e : U ↪ V) (Q : Finset V)
    (hQ : Finset.univ.map e = Q) (p : ℝ) (h : CutDenseOn F Q p) : IsCutDense (F.comap e) p := by
  intro S
  have hS : S.map e ⊆ Q := by rw [← hQ]; exact Finset.map_subset_map.mpr (Finset.subset_univ S)
  have h1 := h (S.map e) hS
  rw [Finset.card_map] at h1
  have hc : (Q \ S.map e).card = Sᶜ.card := by
    have a := Finset.card_sdiff_add_card_eq_card hS
    have b : Q.card = Fintype.card U := by rw [← hQ, Finset.card_map, Finset.card_univ]
    rw [Finset.card_compl, Finset.card_map] at *
    omega
  rw [hc] at h1
  refine le_trans h1 ?_
  have : ((S.map e ×ˢ (Q \ S.map e)).filter fun x => F.Adj x.1 x.2).card ≤
      ((F.comap e).interedges S Sᶜ).card := by
    apply Finset.card_le_card_of_surjOn (fun x : U × U => (e x.1, e x.2))
    intro x hx
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, Finset.mem_sdiff,
      Finset.mem_map] at hx
    obtain ⟨⟨⟨a, ha, hax⟩, hx2, hx2'⟩, hadj⟩ := hx
    have : x.2 ∈ Finset.univ.map e := by rw [hQ]; exact hx2
    obtain ⟨b, -, hbx⟩ := Finset.mem_map.mp this
    refine ⟨(a, b), ?_, ?_⟩
    · simp only [Finset.mem_coe, SimpleGraph.interedges, Rel.interedges, Finset.mem_filter,
        Finset.mem_product, Finset.mem_compl, SimpleGraph.comap_adj]
      refine ⟨⟨ha, ?_⟩, ?_⟩
      · intro hb; exact hx2' ⟨b, hb, hbx⟩
      · rw [hax, hbx]; exact hadj
    · simp only [hax, hbx]
  exact_mod_cast this

/-- A perfect matching of a bipartite graph gives a bijection between the sides. -/
theorem conv {V : Type*} (G : SimpleGraph V) (A B Q : Finset V) (hA : A ⊆ Q) (hB : B ⊆ Q)
    (H : SimpleGraph {v // v ∈ Q}) (hHG : ∀ u w, H.Adj u w → G.Adj u.1 w.1)
    (hAB : ∀ u w, H.Adj u w → u.1 ∈ A → w.1 ∈ B) (hBA : ∀ u w, H.Adj u w → u.1 ∈ B → w.1 ∈ A)
    (M : H.Subgraph) (hM : M.IsPerfectMatching) :
    ∃ f : ↥A → ↥B, Function.Bijective f ∧ ∀ x : ↥A, G.Adj (x : V) (f x : V) := by
  have hu := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
  let g : {v // v ∈ Q} → {v // v ∈ Q} := fun v => Classical.choose (hu v).exists
  have hg : ∀ v, M.Adj v (g v) := fun v => Classical.choose_spec (hu v).exists
  have hguniq : ∀ v w, M.Adj v w → w = g v := fun v w h => (hu v).unique h (hg v)
  have hgg : ∀ v, g (g v) = v := fun v => ((hguniq (g v) v (hg v).symm)).symm
  let f : ↥A → ↥B := fun x =>
    ⟨(g ⟨x.1, hA x.2⟩).1, hAB _ _ (M.adj_sub (hg ⟨x.1, hA x.2⟩)) x.2⟩
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro x y hxy
    have h0 : (f x).1 = (f y).1 := congrArg Subtype.val hxy
    have h1 : g ⟨x.1, hA x.2⟩ = g ⟨y.1, hA y.2⟩ := Subtype.ext h0
    have h2 := congrArg g h1
    rw [hgg, hgg] at h2
    have h3 : (x : V) = y := congrArg (fun z : {v // v ∈ Q} => (z : V)) h2
    exact Subtype.ext h3
  · intro b
    let b' : {v // v ∈ Q} := ⟨b.1, hB b.2⟩
    have ha : (g b').1 ∈ A := hBA b' (g b') (M.adj_sub (hg b')) b.2
    refine ⟨⟨(g b').1, ha⟩, ?_⟩
    apply Subtype.ext
    show (g ⟨(g b').1, hA ha⟩).1 = b.1
    have e1 : (⟨(g b').1, hA ha⟩ : {v // v ∈ Q}) = g b' := Subtype.ext rfl
    rw [e1, hgg]
  · intro x
    exact hHG _ _ (M.adj_sub (hg ⟨x.1, hA x.2⟩))

end MHx_LMb

open MHx_LMb in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L0 R0 X Y : Finset V) (D δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hD : 0 < D) (hL : 1 ≤ L0.card)
    (hgood : GoodPair G L0 R0 D δ)
    (hLX : Disjoint L0 X) (hLY : Disjoint L0 Y) (hRX : Disjoint R0 X) (hRY : Disjoint R0 Y)
    (hXY : Disjoint X Y) (hXYc : X.card = Y.card)
    (hX : ∀ x ∈ X, D / 2 ≤ (nbrCount G x R0 : ℝ)) (hY : ∀ y ∈ Y, D / 2 ≤ (nbrCount G y L0 : ℝ))
    (hR0X : ∀ v ∈ R0, (nbrCount G v X : ℝ) ≤ δ * D / 100)
    (hL0Y : ∀ v ∈ L0, (nbrCount G v Y : ℝ) ≤ δ * D / 100) :
    ∃ f : ↥(L0 ∪ X) → ↥(R0 ∪ Y), Function.Bijective f ∧ ∀ x : ↥(L0 ∪ X), G.Adj (x : V) (f x : V) := by
  obtain ⟨hLR, hLRc, hcutG, hdegG⟩ := hgood
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset V, Q = L0 ∪ R0 ∪ X ∪ Y := ⟨_, rfl⟩
  have hQsub : Q ⊆ L0 ∪ R0 ∪ X ∪ Y := by rw [hQ]
  have hL0Q : L0 ⊆ Q := by rw [hQ]; intro v hv; simp [hv]
  have hR0Q : R0 ⊆ Q := by rw [hQ]; intro v hv; simp [hv]
  have hXQ : X ⊆ Q := by rw [hQ]; intro v hv; simp [hv]
  have hYQ : Y ⊆ Q := by rw [hQ]; intro v hv; simp [hv]
  have hAQ : L0 ∪ X ⊆ Q := Finset.union_subset hL0Q hXQ
  have hBQ : R0 ∪ Y ⊆ Q := Finset.union_subset hR0Q hYQ
  have hPQ : Disjoint (L0 ∪ X) (R0 ∪ Y) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hLR, hLY⟩,
      Finset.disjoint_union_right.mpr ⟨hRX.symm, hXY⟩⟩
  let instW : DecidableEq {v // v ∈ Q} := fun a b => Classical.propDecidable (a = b)
  obtain ⟨L', hL'⟩ : ∃ L' : Finset {v // v ∈ Q}, L' = L0.subtype (· ∈ Q) := ⟨_, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R' : Finset {v // v ∈ Q}, R' = R0.subtype (· ∈ Q) := ⟨_, rfl⟩
  obtain ⟨X', hX'⟩ : ∃ X' : Finset {v // v ∈ Q}, X' = X.subtype (· ∈ Q) := ⟨_, rfl⟩
  obtain ⟨Y', hY'⟩ : ∃ Y' : Finset {v // v ∈ Q}, Y' = Y.subtype (· ∈ Q) := ⟨_, rfl⟩
  have memL' : ∀ w, w ∈ L' ↔ w.1 ∈ L0 := by intro w; rw [hL', Finset.mem_subtype]
  have memR' : ∀ w, w ∈ R' ↔ w.1 ∈ R0 := by intro w; rw [hR', Finset.mem_subtype]
  have memX' : ∀ w, w ∈ X' ↔ w.1 ∈ X := by intro w; rw [hX', Finset.mem_subtype]
  have memY' : ∀ w, w ∈ Y' ↔ w.1 ∈ Y := by intro w; rw [hY', Finset.mem_subtype]
  let e : {u // u ∈ L' ∪ R'} ↪ V :=
    (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)
  have he : ∀ u, e u = u.1.1 := fun u => rfl
  have hQe : Finset.univ.map e = L0 ∪ R0 := by
    ext w
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, rfl⟩
      have := u.2
      rw [Finset.mem_union, memL', memR'] at this
      rw [he, Finset.mem_union]; exact this
    · intro hw
      have hwQ : w ∈ Q := Finset.union_subset hL0Q hR0Q hw
      have hu : (⟨w, hwQ⟩ : {v // v ∈ Q}) ∈ L' ∪ R' := by
        rw [Finset.mem_union, memL', memR']; exact Finset.mem_union.mp hw
      exact ⟨⟨⟨w, hwQ⟩, hu⟩, rfl⟩
  have hαeq : δ * D / (5 * (L0.card : ℝ)) * (L0.card : ℝ) / D = δ / 5 := by
    have : (0 : ℝ) < L0.card := by exact_mod_cast hL
    field_simp
  have hdisj : Disjoint L' R' := by rw [hL', hR']; exact disj_sub _ _ _ hLR
  have hcover : L' ∪ R' ∪ X' ∪ Y' = Finset.univ := by
    ext w
    simp only [Finset.mem_union, memL', memR', memX', memY', Finset.mem_univ, iff_true]
    have := hQsub w.2
    simpa only [Finset.mem_union] using this
  have cL : L'.card = L0.card := by rw [hL']; exact card_sub _ _ hL0Q
  have cR : R'.card = L0.card := by rw [hR', card_sub _ _ hR0Q]; exact hLRc.symm
  have cXY : X'.card = Y'.card := by rw [hX', hY', card_sub _ _ hXQ, card_sub _ _ hYQ, hXYc]
  let H₀ : SimpleGraph {u // u ∈ L' ∪ R'} := (bipGraph G L0 R0).comap e
  let H : SimpleGraph {v // v ∈ Q} := (bipGraph G (L0 ∪ X) (R0 ∪ Y)).comap Subtype.val
  have hH₀bip : H₀.IsBipartiteWith {v | (v : {v // v ∈ Q}) ∈ L'} {v | (v : {v // v ∈ Q}) ∈ R'} := by
    constructor
    · rw [Set.disjoint_left]; intro a ha hb
      simp only [Set.mem_setOf_eq, memL', memR'] at ha hb
      exact Finset.disjoint_left.mp hLR ha hb
    · intro v w h
      simp only [H₀, SimpleGraph.comap_adj, he, bip_adj] at h
      simp only [Set.mem_setOf_eq, memL', memR']
      exact h.2
  have hHbip : H.IsBipartiteWith (↑(L' ∪ X') : Set {v // v ∈ Q}) (↑(R' ∪ Y') : Set {v // v ∈ Q}) := by
    constructor
    · rw [Set.disjoint_left]; intro a ha hb
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, memL', memR', memX', memY'] at ha hb
      have ha' : a.1 ∈ L0 ∪ X := Finset.mem_union.mpr ha
      have hb' : a.1 ∈ R0 ∪ Y := Finset.mem_union.mpr hb
      exact Finset.disjoint_left.mp hPQ ha' hb'
    · intro v w h
      simp only [H, SimpleGraph.comap_adj, bip_adj] at h
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, memL', memR', memX', memY']
      simpa only [Finset.mem_union] using h.2
  have hsub : ∀ u v, H₀.Adj u v → H.Adj (u : {v // v ∈ Q}) (v : {v // v ∈ Q}) := by
    intro u v h
    simp only [H₀, H, SimpleGraph.comap_adj, he, bip_adj] at h ⊢
    refine ⟨h.1, ?_⟩
    rcases h.2 with h' | h'
    · exact Or.inl ⟨Finset.mem_union_left _ h'.1, Finset.mem_union_left _ h'.2⟩
    · exact Or.inr ⟨Finset.mem_union_left _ h'.1, Finset.mem_union_left _ h'.2⟩
  have hcut : IsCutDense H₀ (δ * D / (5 * (L0.card : ℝ))) :=
    cut_comap (bipGraph G L0 R0) e (L0 ∪ R0) hQe _ hcutG
  have hdeg : ∀ v, |(H₀.degree v : ℝ) - D| ≤ δ / 100 * D := by
    intro v
    simp only [H₀]
    rw [degree_comap, hQe, he]
    have hv := v.2
    rw [Finset.mem_union, memL', memR'] at hv
    rcases hv with hv | hv
    · rw [nbr_bip_all1 G L0 R0 _ hv hLR]; exact (hdegG _).2
    · rw [nbr_bip_all2 G L0 R0 _ hv hLR]; exact (hdegG _).1
  have hXn : ∀ x ∈ X', D / 2 ≤ (nbrCount H x R' : ℝ) := by
    intro x hx
    rw [memX'] at hx
    simp only [H]
    rw [hR', nbr_comap _ _ _ hR0Q,
      nbr_bip1 _ _ _ _ _ (Finset.mem_union_right _ hx) Finset.subset_union_left]
    exact hX _ hx
  have hYn : ∀ y ∈ Y', D / 2 ≤ (nbrCount H y L' : ℝ) := by
    intro x hx
    rw [memY'] at hx
    simp only [H]
    rw [hL', nbr_comap _ _ _ hL0Q,
      nbr_bip2 _ _ _ _ _ (Finset.mem_union_right _ hx) Finset.subset_union_left]
    exact hY _ hx
  have hRd : ∀ v ∈ R', (nbrCount H v X' : ℝ) ≤
      δ * D / (5 * (L0.card : ℝ)) * (L0.card : ℝ) / D * D / 20 := by
    intro x hx
    rw [memR'] at hx
    rw [hαeq]
    simp only [H]
    rw [hX', nbr_comap _ _ _ hXQ,
      nbr_bip2 _ _ _ _ _ (Finset.mem_union_left _ hx) Finset.subset_union_right]
    have := hR0X _ hx
    linarith
  have hLd : ∀ v ∈ L', (nbrCount H v Y' : ℝ) ≤
      δ * D / (5 * (L0.card : ℝ)) * (L0.card : ℝ) / D * D / 20 := by
    intro x hx
    rw [memL'] at hx
    rw [hαeq]
    simp only [H]
    rw [hY', nbr_comap _ _ _ hYQ,
      nbr_bip1 _ _ _ _ _ (Finset.mem_union_left _ hx) Finset.subset_union_right]
    have := hL0Y _ hx
    linarith
  obtain ⟨M, hM⟩ := MildHamilton.Main.lemma_5_1 L' R' X' Y' L0.card
    (δ * D / (5 * (L0.card : ℝ))) (δ / 100) D hdisj
    (by rw [hL', hX']; exact disj_sub _ _ _ hLX) (by rw [hL', hY']; exact disj_sub _ _ _ hLY)
    (by rw [hR', hX']; exact disj_sub _ _ _ hRX) (by rw [hR', hY']; exact disj_sub _ _ _ hRY)
    (by rw [hX', hY']; exact disj_sub _ _ _ hXY) hcover cL cR cXY H₀ H hH₀bip hHbip hsub hcut hD
    (by positivity) hdeg (by rw [hαeq]; positivity) (by rw [hαeq]; linarith)
    (by rw [hαeq]; linarith) hXn hYn hRd hLd
  refine conv G (L0 ∪ X) (R0 ∪ Y) Q hAQ hBQ H (fun u w h => h.1) ?_ ?_ M hM
  · intro u w h hu
    rcases h.2 with h' | h'
    · exact h'.2
    · exact absurd h'.1 (Finset.disjoint_left.mp hPQ hu)
  · intro u w h hu
    rcases h.2 with h' | h'
    · exact absurd hu (Finset.disjoint_left.mp hPQ h'.1)
    · exact h'.2
