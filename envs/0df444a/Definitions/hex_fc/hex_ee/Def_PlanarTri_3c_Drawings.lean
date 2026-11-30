-- Prove2me | Definitions.hex_fc.hex_ee.Def_PlanarTri_3c_Drawings
-- name    : PlanarTri_3c_Drawings
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T21:36:50.617305+00:00
-- url     : https://prove2.me/theorems/fcee2608-9c26-4750-a92b-9b9c18a677ca
-- title:
--   From planar drawings to polygonal drawings, and the triangular map of a maximal planar drawing
-- statement:
--   Library module (part 3 of 3), building on `PlanarTri_2c_Faces`.
--
--   1. Every drawing in the sense of `WilliamsonShmoys.HasPlanarDrawingOn` can be replaced by a polygonal drawing `WSPlanar.PDraw H` with the same vertex positions whose edges are simple polygonal chains.
--   2. If an arc joins two vertex positions and meets the drawing only at its ends, then $H$ plus that edge again has a planar drawing.
--   3. **Main theorem** `WSPlanar.maximal_triangular`: if $H$ is a graph on a finite linearly ordered vertex set with at least $3$ vertices that has a planar drawing, and no proper supergraph on the same vertex set has one, then $H$ carries a `WilliamsonShmoys.TriangularMap` (faces are the orbits of the face permutation of the drawing's rotation system, all of length $3$).
--
--   **Formalization Note.** Sorry-free. Namespace `WSPlanar`.
-- source:
--   Standard argument that a maximal plane graph is a triangulation; see R. Diestel, Graph Theory (5th ed., Springer 2017), Section 4.2 (Proposition 4.2.8: every maximal plane graph with at least three vertices is a triangulation); polygonal Jordan curve and plane-graph facts from the Schoenflies_* platform library.

import Definitions.hex_74.hex_3f.Def_PlanarTri_2c_Faces

-- ===== from Solutions/PL/Draw.lean =====
section
/-! # From `HasPlanarDrawingOn` to `PDraw`, and adding an edge along an arc -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

section Helpers

open Set Schoenflies
open scoped Graph

namespace WSPlanar

/-- consecutive pairs of a list of plane points -/
def CPP (l : List Plane) (a b : Plane) : Prop :=
  ∃ i : ℕ, ∃ h : i + 1 < l.length, l[i] = a ∧ l[i + 1] = b

theorem cpp_cons {u : Plane} {l : List Plane} {a b : Plane} (h : CPP (u :: l) a b) :
    (a = u ∧ l.head? = some b) ∨ CPP l a b := by
  obtain ⟨i, hi, ha, hb⟩ := h
  rcases i with _ | i
  · left
    simp at ha hb
    refine ⟨ha.symm, ?_⟩
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp at hi; omega)]; simp [hb]
  · right; exact ⟨i, by simp at hi; omega, by simpa using ha, by simpa using hb⟩

theorem path_list {β : Type*} {G : Graph Plane β} (drawing : β → ℝ → Plane)
    (hseg : ∀ e a b, G.IsLink e a b → Graph.edgeArc drawing e = segment ℝ a b)
    {u v : Plane} {W : List β} (hP : G.IsPath u W v) :
    ∃ ws : List Plane, ∃ h : ws ≠ [], ws.head h = u ∧ ws.getLast h = v ∧ ws.Nodup ∧
      (∀ x ∈ ws, x ∈ G.walkVertices u W) ∧ (∀ a b, CPP ws a b → ∃ e ∈ W, G.IsLink e a b) ∧
      ws.length = W.length + 1 ∧ (W ≠ [] → poly ws = Graph.edgesCover drawing W) := by
  induction hP with
  | @nil x hx =>
    refine ⟨[x], by simp, rfl, rfl, by simp, ?_, ?_, rfl, fun h => absurd rfl h⟩
    · intro y hy; simp at hy; subst hy; exact Graph.mem_walkVertices_self
    · intro a b h; obtain ⟨i, hi, -⟩ := h; simp at hi
  | @cons u w v e W hl hW hfresh ih =>
    obtain ⟨ws, hne, hh, hlast, hnd, hmem, hcp, hlen, hpoly⟩ := ih
    refine ⟨u :: ws, by simp, rfl, by rw [List.getLast_cons hne]; exact hlast, ?_, ?_, ?_, ?_, ?_⟩
    · refine List.nodup_cons.2 ⟨fun hu => hfresh (hmem u hu), hnd⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Graph.mem_walkVertices_self
      · exact Graph.mem_walkVertices_cons_of_mem hl (hmem x hx)
    · intro a b h
      rcases cpp_cons h with ⟨rfl, hb⟩ | h
      · refine ⟨e, List.mem_cons_self, ?_⟩
        have : b = w := by
          rw [List.head?_eq_some_head hne] at hb; rw [← hh]; exact (Option.some.inj hb).symm
        rw [this]; exact hl
      · obtain ⟨f, hf, hfl⟩ := hcp a b h
        exact ⟨f, List.mem_cons_of_mem _ hf, hfl⟩
    · simp [hlen]
    · intro _
      rw [poly_cons_of_ne_nil hne, hh, Graph.edgesCover_cons, hseg e u w hl]
      rcases eq_or_ne W [] with rfl | hW
      · obtain rfl : w = v := hW.isWalk.eq_of_nil
        have : ws = [w] := by
          match ws, hlen, hne, hh with
          | [a], _, _, h => simp at h; rw [h]
        rw [this, Graph.edgesCover_nil]
        simp only [poly_singleton]
        ext z; simp only [mem_union, mem_singleton_iff, mem_empty_iff_false, or_false]
        constructor
        · rintro (h | rfl); exact h; exact right_mem_segment ℝ _ _
        · exact Or.inl
      · rw [hpoly hW]


theorem simple_chain {A : Set Plane} {p q : Plane} (harc : IsArcBetween A p q)
    (hpoly : IsPolygonal A) (hpq : p ≠ q) :
    ∃ ws : List Plane, ∃ h : ws ≠ [], ws.head h = p ∧ ws.getLast h = q ∧ ws.Nodup ∧
      2 ≤ ws.length ∧ poly ws = A ∧
      (∀ a b c d, CPP ws a b → CPP ws c d → s(a, b) ≠ s(c, d) →
        ∀ z ∈ segment ℝ a b, z ∈ segment ℝ c d → z = a ∨ z = b) ∧
      (∀ a b, CPP ws a b → ∀ x ∈ ws, x ∈ segment ℝ a b → x = a ∨ x = b) := by
  classical
  obtain ⟨vs, rfl⟩ := hpoly
  have hcov : cover (segsOf vs) = poly vs := cover_segsOf_eq harc.left_mem harc.right_mem hpq
  have hnd := segsOf_nondeg vs
  obtain ⟨pts₀, hEnds₀, hMeets₀⟩ := exists_cut_points (segsOf vs)
  set pts : List Plane := p :: q :: pts₀ with hpts
  have hEnds : EndsAreCut (segsOf vs) pts := fun P hP z hz => by
    simp [hpts, hEnds₀ P hP z hz]
  have hMeets : MeetsAreCut (segsOf vs) pts := by
    intro P hP Q hQ hPQ hne
    obtain ⟨u, v, huv, hu, hv⟩ := hMeets₀ P hP Q hQ hPQ hne
    exact ⟨u, v, huv, by simp [hpts, hu], by simp [hpts, hv]⟩
  have hdraw : Graph.IsDrawing (overlayGraph (segsOf vs) pts) segmentDrawing :=
    overlayGraph_isDrawing (segsOf vs) pts hnd hEnds hMeets
  have hreach : (overlayGraph (segsOf vs) pts).Reaches p q :=
    overlayGraph_reaches hnd (hcov ▸ harc.isArc.isConnected.isPreconnected) hEnds hMeets
      (by simp [hpts]) (by simp [hpts]) (hcov ▸ harc.left_mem) (hcov ▸ harc.right_mem)
  obtain ⟨W, hpath⟩ := hreach.exists_isPath
  have hWne : W ≠ [] := by
    rintro rfl; exact hpq hpath.isWalk.eq_of_nil
  have hseg : ∀ e a b, (overlayGraph (segsOf vs) pts).IsLink e a b →
      Graph.edgeArc segmentDrawing e = segment ℝ a b := by
    intro e a b hl
    rw [edgeArc_segmentDrawing]
    rcases (overlayGraph_isLink.1 hl).2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact segment_symm ℝ _ _
  obtain ⟨ws, hne, hh, hl, hnodup, hmem, hcp, hlen, hpw⟩ := path_list segmentDrawing hseg hpath
  have harcW : IsArcBetween (Graph.edgesCover segmentDrawing W) p q :=
    hdraw.path_isArcBetween hpath hWne
  have hsub : Graph.edgesCover segmentDrawing W ⊆ poly vs := by
    rw [← hcov, ← overlayGraph_pointSet (segsOf vs) pts]
    exact Graph.edgesCover_subset_pointSet fun e he => hpath.isWalk.edge_mem he
  refine ⟨ws, hne, hh, hl, hnodup, ?_, ?_, ?_, ?_⟩
  · have : W.length ≠ 0 := fun h => hWne (List.eq_nil_of_length_eq_zero h)
    omega
  · rw [hpw hWne]; exact harc.eqOfSubsetX harcW hsub
  · intro a b c d hab hcd hne' z hz1 hz2
    obtain ⟨e, he, hel⟩ := hcp a b hab
    obtain ⟨f, hf, hfl⟩ := hcp c d hcd
    by_cases hef : e = f
    · subst hef
      exfalso; apply hne'
      rcases hel.eq_and_eq_or_eq_and_eq hfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
    · rw [← hseg e a b hel] at hz1
      rw [← hseg f c d hfl] at hz2
      obtain ⟨-, hinc, -⟩ := hdraw.edge_inter hel.edge_mem hfl.edge_mem hef hz1 hz2
      exact hinc.eq_or_eq_of_isLink hel
  · intro a b hab x hx hxs
    obtain ⟨e, he, hel⟩ := hcp a b hab
    rw [← hseg e a b hel] at hxs
    exact hdraw.vertex_mem_edgeArc hel (hpath.isWalk.walkVertices_subset (hmem x hx)) hxs


/-! ### Transport between `Plane` and `ℂ` -/

/-- The isometry `Plane ≃ ℂ`. -/
noncomputable def LL : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

theorem LL_segment (a b : Plane) : LL '' segment ℝ a b = segment ℝ (LL a) (LL b) :=
  image_segment ℝ (LL.toLinearEquiv.toLinearMap.toAffineMap) a b

theorem LL_symm_segment (a b : ℂ) : LL.symm '' segment ℝ a b = segment ℝ (LL.symm a) (LL.symm b) :=
  image_segment ℝ (LL.symm.toLinearEquiv.toLinearMap.toAffineMap) a b

theorem cpoly_map : ∀ l : List Plane, cpoly (l.map LL) = LL '' poly l
  | [] => by simp [cpoly]
  | [v] => by simp [cpoly]
  | u :: v :: rest => by
    rw [List.map_cons, List.map_cons, cpoly, ← List.map_cons, cpoly_map (v :: rest), poly,
      image_union, LL_segment]

theorem consec_map {l : List Plane} {a b : ℂ} (h : ConsecPair (l.map LL) a b) :
    ∃ a' b', CPP l a' b' ∧ a = LL a' ∧ b = LL b' := by
  obtain ⟨i, hi, ha, hb⟩ := h
  simp only [List.length_map] at hi
  refine ⟨l[i], l[i+1], ⟨i, hi, rfl, rfl⟩, ?_, ?_⟩
  · rw [← ha]; simp
  · rw [← hb]; simp

theorem cpp_reverse {l : List Plane} {a b : Plane} (h : CPP l.reverse a b) : CPP l b a := by
  obtain ⟨i, hi, ha, hb⟩ := h
  simp only [List.length_reverse] at hi
  refine ⟨l.length - 1 - (i + 1), by omega, ?_, ?_⟩
  · rw [← hb, List.getElem_reverse]
  · rw [← ha, List.getElem_reverse]; congr 1; omega

/-- A simple chain realising the arc `A` from `p` to `q`. -/
def Good (l : List Plane) (p q : Plane) (A : Set Plane) : Prop :=
  ∃ h : l ≠ [], l.head h = p ∧ l.getLast h = q ∧ l.Nodup ∧ 2 ≤ l.length ∧ poly l = A ∧
      (∀ a b c d, CPP l a b → CPP l c d → s(a, b) ≠ s(c, d) →
        ∀ z ∈ segment ℝ a b, z ∈ segment ℝ c d → z = a ∨ z = b) ∧
      (∀ a b, CPP l a b → ∀ x ∈ l, x ∈ segment ℝ a b → x = a ∨ x = b)

theorem Good.reverse {l : List Plane} {p q : Plane} {A : Set Plane} (h : Good l p q A) :
    Good l.reverse q p A := by
  obtain ⟨hne, hh, hl, hnd, hlen, hpoly, hmeet, havoid⟩ := h
  refine ⟨by simpa using hne, by rw [List.head_reverse]; exact hl,
    by rw [List.getLast_reverse]; exact hh, List.nodup_reverse.2 hnd, by simpa using hlen,
    by rw [poly_reverse]; exact hpoly, ?_, ?_⟩
  · intro a b c d hab hcd hne' z hz1 hz2
    have := hmeet b a d c (cpp_reverse hab) (cpp_reverse hcd)
      (by rwa [Sym2.eq_swap, Sym2.eq_swap (a := d)]) z (by rwa [segment_symm])
      (by rwa [segment_symm])
    tauto
  · intro a b hab x hx hxs
    have := havoid b a (cpp_reverse hab) x (List.mem_reverse.1 hx) (by rwa [segment_symm])
    tauto


section Build

variable {V : Type} [Fintype V] [LinearOrder V]

theorem exists_good_chains {H : SimpleGraph V} (D : SDraw H)
    (hpoly : ∀ u v, H.Adj u v → IsPolygonal (D.arc u v)) :
    ∃ Q : V → V → List Plane, (∀ u v, Q v u = (Q u v).reverse) ∧
      ∀ u v, H.Adj u v → Good (Q u v) (D.pos u) (D.pos v) (D.arc u v) := by
  classical
  have hC : ∀ u v, ∃ l : List Plane, H.Adj u v → Good l (D.pos u) (D.pos v) (D.arc u v) := by
    intro u v
    by_cases h : H.Adj u v
    · obtain ⟨ws, hws⟩ := simple_chain (D.isArc u v h) (hpoly u v h)
        (fun he => h.ne (D.pos_inj he))
      exact ⟨ws, fun _ => hws⟩
    · exact ⟨[], fun h' => absurd h' h⟩
  choose C hC using hC
  let C' : V → V → List Plane := fun u v => if H.Adj u v then C u v else []
  have hC'0 : ∀ u, C' u u = [] := fun u => by simp [C']
  refine ⟨fun u v => if u < v then C' u v else (C' v u).reverse, ?_, ?_⟩
  · intro u v
    rcases lt_trichotomy u v with h | rfl | h
    · simp [h, not_lt.2 h.le]
    · simp [hC'0]
    · simp [h, not_lt.2 h.le]
  · intro u v h
    rcases lt_trichotomy u v with h' | rfl | h'
    · simp only [h', if_true, C', if_pos h]; exact hC u v h
    · exact absurd h H.irrefl
    · simp only [not_lt.2 h'.le, if_false, C', if_pos h.symm]
      rw [D.arc_symm]; exact (hC v u h.symm).reverse

theorem sym2_mem {a b u v w : V} (hs : s(a, b) = s(u, v)) (hw : w = a ∨ w = b) :
    w = u ∨ w = v := by
  rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto

theorem pdraw_of_sdraw {H : SimpleGraph V} (D : SDraw H)
    (hpoly : ∀ u v, H.Adj u v → IsPolygonal (D.arc u v)) : Nonempty (PDraw H) := by
  classical
  obtain ⟨Q, hrev, hQ⟩ := exists_good_chains D hpoly
  have hcp : ∀ u v, H.Adj u v → cpoly ((Q u v).map LL) = LL '' D.arc u v := by
    intro u v h
    obtain ⟨-, -, -, -, -, hp, -, -⟩ := hQ u v h
    rw [cpoly_map, hp]
  refine ⟨{ pos := fun v => LL (D.pos v)
            pos_inj := fun a b h => D.pos_inj (LL.injective h)
            path := fun u v => (Q u v).map LL
            path_rev := fun u v => by rw [hrev, List.map_reverse]
            path_len := fun u v h => by
              obtain ⟨-, -, -, -, hl, -⟩ := hQ u v h; simpa using hl
            path_head := fun u v h => by
              obtain ⟨hne, hh, -⟩ := hQ u v h
              rw [List.head?_map, List.head?_eq_some_head hne, hh]; rfl
            path_last := fun u v h => by
              obtain ⟨hne, -, hl, -⟩ := hQ u v h
              rw [List.getLast?_map, List.getLast?_eq_some_getLast hne, hl]; rfl
            path_nodup := fun u v h => by
              obtain ⟨-, -, -, hnd, -⟩ := hQ u v h
              exact hnd.map LL.injective
            arc := fun u v h => by
              rw [hcp u v h]
              obtain ⟨f, hc, hi, him, h0, h1⟩ := D.isArc u v h
              refine ⟨fun t => LL (f t), LL.continuous.comp_continuousOn hc,
                fun a ha b hb hab => hi ha hb (LL.injective hab), ?_, by simp [h0], by simp [h1]⟩
              rw [← him, Set.image_image]
            arc_vert := fun u v w h hw => by
              rw [hcp u v h] at hw
              obtain ⟨z, hz, hzw⟩ := hw
              rw [LL.injective hzw] at hz
              exact D.vert u v w h hz
            arc_inter := fun u v x y h1 h2 hne z hz1 hz2 => by
              rw [hcp u v h1] at hz1; rw [hcp x y h2] at hz2
              obtain ⟨z1, hz1, rfl⟩ := hz1
              obtain ⟨z2, hz2, he⟩ := hz2
              rw [LL.injective he] at hz2
              obtain ⟨w, hw, hw1, hw2⟩ := D.inter u v x y h1 h2 hne z1 hz1 hz2
              exact ⟨w, by rw [hw], hw1, hw2⟩
            seg_meet := fun u v h a b c d hab hcd hne z hz1 hz2 => by
              obtain ⟨-, -, -, -, -, -, hmeet, -⟩ := hQ u v h
              obtain ⟨a', b', hab', rfl, rfl⟩ := consec_map hab
              obtain ⟨c', d', hcd', rfl, rfl⟩ := consec_map hcd
              rw [← LL_segment] at hz1 hz2
              obtain ⟨z1, hz1, rfl⟩ := hz1
              obtain ⟨z2, hz2, he⟩ := hz2
              rw [LL.injective he] at hz2
              have hne' : s(a', b') ≠ s(c', d') := by
                intro hs; apply hne; simpa using congrArg (Sym2.map LL) hs
              rcases hmeet a' b' c' d' hab' hcd' hne' z1 hz1 hz2 with h | h <;> simp [h]
            seg_avoid := fun u v h a b hab x hx hxs => by
              obtain ⟨-, -, -, -, -, -, -, havoid⟩ := hQ u v h
              obtain ⟨a', b', hab', rfl, rfl⟩ := consec_map hab
              obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
              rw [← LL_segment] at hxs
              obtain ⟨y, hy, he⟩ := hxs
              rw [LL.injective he] at hy
              rcases havoid a' b' hab' x' hx' hy with h | h <;> simp [h] }⟩

end Build


section Add

variable {V : Type} [Fintype V] [LinearOrder V]

theorem carc_reverse {A : Set ℂ} {p q : ℂ} (h : CArc A p q) : CArc A q p := by
  obtain ⟨f, hc, hi, him, h0, h1⟩ := h
  have hmap : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨fun t => f (1 - t), ?_, ?_, ?_, by simp [h1], by simp [h0]⟩
  · exact hc.comp (continuous_const.sub continuous_id).continuousOn hmap
  · intro a ha b hb hab
    have := hi (hmap a ha) (hmap b hb) hab
    linarith
  · rw [← him]; ext z; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨1 - t, hmap t ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨1 - t, hmap t ht, by simp⟩

theorem isArc_of_carc {A : Set ℂ} {p q : ℂ} (h : CArc A p q) :
    IsArcBetween (LL.symm '' A) (LL.symm p) (LL.symm q) := by
  obtain ⟨f, hc, hi, him, h0, h1⟩ := h
  refine ⟨fun t => LL.symm (f t), LL.symm.continuous.comp_continuousOn hc,
    fun a ha b hb hab => hi ha hb (LL.symm.injective hab), ?_, by simp [h0], by simp [h1]⟩
  rw [← him, Set.image_image]

variable {H : SimpleGraph V}

/-- The arc of an edge, read with increasing labels. -/
def oarc (D : PDraw H) (u v : V) : Set ℂ :=
  if u < v then cpoly (D.path u v) else cpoly (D.path v u)

theorem oarc_symm (D : PDraw H) (u v : V) : oarc D u v = oarc D v u := by
  unfold oarc
  rcases lt_trichotomy u v with h | rfl | h
  · simp [h, not_lt.2 h.le]
  · rfl
  · simp [h, not_lt.2 h.le]

theorem oarc_eq (D : PDraw H) {u v : V} (h : H.Adj u v) :
    ∃ a b, H.Adj a b ∧ s(a, b) = s(u, v) ∧ oarc D u v = cpoly (D.path a b) := by
  unfold oarc
  by_cases huv : u < v
  · exact ⟨u, v, h, rfl, by simp [huv]⟩
  · exact ⟨v, u, h.symm, Sym2.eq_swap, by simp [huv]⟩

theorem oarc_carc (D : PDraw H) {u v : V} (h : H.Adj u v) :
    CArc (oarc D u v) (D.pos u) (D.pos v) := by
  unfold oarc
  by_cases huv : u < v
  · simp only [huv, if_true]; exact D.arc u v h
  · simp only [huv, if_false]; exact carc_reverse (D.arc v u h.symm)

theorem oarc_sub (D : PDraw H) {u v : V} (h : H.Adj u v) : oarc D u v ⊆ D.K := by
  obtain ⟨a, b, hab, -, he⟩ := oarc_eq D h
  rw [he]; exact fun z hz => D.mem_K_of_mem_cpoly hab hz

theorem adj_sup_edge {x y u v : V} (h : (H ⊔ SimpleGraph.edge x y).Adj u v) :
    s(u, v) = s(x, y) ∨ H.Adj u v := by
  rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at h
  rcases h with h | ⟨h | h, -⟩
  · exact Or.inr h
  · left; rw [h.1, h.2]
  · left; rw [h.1, h.2]; exact Sym2.eq_swap

end Add


section Add2

variable {V : Type} [Fintype V] [LinearOrder V] {H : SimpleGraph V}

theorem sdraw_add (D : PDraw H) {x y : V} {A : Set ℂ} (hA : CArc A (D.pos x) (D.pos y))
    (hAK : ∀ q ∈ A, q ∈ D.K → q = D.pos x ∨ q = D.pos y) :
    Nonempty (SDraw (H ⊔ SimpleGraph.edge x y)) := by
  classical
  let B : V → V → Set ℂ := fun u v => if s(u, v) = s(x, y) then A else oarc D u v
  have hBnew : ∀ u v, s(u, v) = s(x, y) → B u v = A := fun u v h => if_pos h
  have hBold : ∀ u v, s(u, v) ≠ s(x, y) → B u v = oarc D u v := fun u v h => if_neg h
  have hnewarc : ∀ u v, s(u, v) = s(x, y) → CArc A (D.pos u) (D.pos v) := by
    intro u v h
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hA
    · exact carc_reverse hA
  have hAvert : ∀ w, D.pos w ∈ A → w = x ∨ w = y := fun w hw =>
    (hAK _ hw (D.pos_mem_K w)).imp (fun h => D.pos_inj h) (fun h => D.pos_inj h)
  have key : ∀ (z1 : ℂ) (u v p q : V), s(u, v) = s(x, y) → H.Adj p q → z1 ∈ A →
      z1 ∈ oarc D p q → ∃ w, z1 = D.pos w ∧ (w = u ∨ w = v) ∧ (w = p ∨ w = q) := by
    intro z1 u v p q hs hpq hzA hzO
    obtain ⟨a, b, hab, hs2, he⟩ := oarc_eq D hpq
    have hK := oarc_sub D hpq hzO
    rw [he] at hzO
    rcases hAK z1 hzA hK with rfl | rfl
    · exact ⟨x, rfl, sym2_mem hs.symm (Or.inl rfl), sym2_mem hs2 (D.arc_vert a b x hab hzO)⟩
    · exact ⟨y, rfl, sym2_mem hs.symm (Or.inr rfl), sym2_mem hs2 (D.arc_vert a b y hab hzO)⟩
  refine ⟨⟨fun v => LL.symm (D.pos v), fun a b h => D.pos_inj (LL.symm.injective h),
    fun u v => LL.symm '' B u v, ?_, ?_, ?_, ?_⟩⟩
  · intro u v
    have : B u v = B v u := by
      by_cases hs : s(u, v) = s(x, y)
      · rw [hBnew u v hs, hBnew v u (by rw [Sym2.eq_swap]; exact hs)]
      · rw [hBold u v hs, hBold v u (by rw [Sym2.eq_swap]; exact hs), oarc_symm]
    simp only [this]
  · intro u v h
    by_cases hs : s(u, v) = s(x, y)
    · rw [hBnew u v hs]; exact isArc_of_carc (hnewarc u v hs)
    · rw [hBold u v hs]; exact isArc_of_carc (oarc_carc D ((adj_sup_edge h).resolve_left hs))
  · intro u v w h hw
    obtain ⟨z, hz, hzw⟩ := hw
    rw [LL.symm.injective hzw] at hz
    by_cases hs : s(u, v) = s(x, y)
    · rw [hBnew u v hs] at hz
      exact sym2_mem hs.symm (hAvert w hz)
    · rw [hBold u v hs] at hz
      obtain ⟨a, b, hab, hs', he⟩ := oarc_eq D ((adj_sup_edge h).resolve_left hs)
      rw [he] at hz
      exact sym2_mem hs' (D.arc_vert a b w hab hz)
  · intro u v p q h1 h2 hne z hz1 hz2
    obtain ⟨z1, hz1, rfl⟩ := hz1
    obtain ⟨z2, hz2, he⟩ := hz2
    rw [LL.symm.injective he] at hz2
    suffices hsuf : ∃ w, z1 = D.pos w ∧ (w = u ∨ w = v) ∧ (w = p ∨ w = q) by
      obtain ⟨w, hw, h1, h2⟩ := hsuf; exact ⟨w, by rw [hw], h1, h2⟩
    by_cases hs1 : s(u, v) = s(x, y) <;> by_cases hs2 : s(p, q) = s(x, y)
    · exact absurd (hs1.trans hs2.symm) hne
    · rw [hBnew u v hs1] at hz1; rw [hBold p q hs2] at hz2
      exact key z1 u v p q hs1 ((adj_sup_edge h2).resolve_left hs2) hz1 hz2
    · rw [hBold u v hs1] at hz1; rw [hBnew p q hs2] at hz2
      obtain ⟨w, hw, h1', h2'⟩ :=
        key z1 p q u v hs2 ((adj_sup_edge h1).resolve_left hs1) hz2 hz1
      exact ⟨w, hw, h2', h1'⟩
    · rw [hBold u v hs1] at hz1; rw [hBold p q hs2] at hz2
      have huv := (adj_sup_edge h1).resolve_left hs1
      have hpq := (adj_sup_edge h2).resolve_left hs2
      obtain ⟨a, b, hab, hsab, hea⟩ := oarc_eq D huv
      obtain ⟨c, d, hcd, hscd, hec⟩ := oarc_eq D hpq
      rw [hea] at hz1; rw [hec] at hz2
      obtain ⟨w, hw, hw1, hw2⟩ :=
        D.arc_inter a b c d hab hcd (by rw [hsab, hscd]; exact hne) z1 hz1 hz2
      exact ⟨w, hw, sym2_mem hsab hw1, sym2_mem hscd hw2⟩

end Add2

end WSPlanar

end Helpers

open Complex Set Real Classical

namespace WSPlanar

variable {V : Type} [Fintype V] [LinearOrder V]

theorem exists_pdraw {H : SimpleGraph V} (h : WilliamsonShmoys.HasPlanarDrawingOn H) :
    Nonempty (PDraw H) := by
  obtain ⟨D⟩ := sdraw_of_drawing h
  obtain ⟨D', -, hpoly⟩ := exists_polygonal D
  exact pdraw_of_sdraw D' hpoly

theorem drawable_add {H : SimpleGraph V} (D : PDraw H) {x y : V} (hxy : x ≠ y)
    {A : Set ℂ} (hA : CArc A (D.pos x) (D.pos y))
    (hAK : ∀ q ∈ A, q ∈ D.K → q = D.pos x ∨ q = D.pos y) :
    WilliamsonShmoys.HasPlanarDrawingOn (H ⊔ SimpleGraph.edge x y) := by
  obtain ⟨S⟩ := sdraw_add D hA hAK
  exact drawing_of_sdraw S

end WSPlanar
end

-- ===== from Solutions/PL/Main.lean =====
section
/-! # A maximal planar drawing carries a triangular map -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Complex Set Real Classical

namespace WSPlanar

namespace PDraw

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} (D : PDraw H)

theorem face_iter (d : H.Dart) : ∀ (k : ℕ) {z z' : ℂ}, D.CornerPt d z →
    D.CornerPt (D.phi^[k] d) z' → SameFace D.K z z'
  | 0, _, _, hz, hz' => D.cornerPt_sameFace hz hz'
  | k + 1, z, z', hz, hz' => by
    obtain ⟨y, hy⟩ := D.exists_cornerPt (D.phi^[k] d)
    rw [Function.iterate_succ_apply'] at hz'
    exact (face_iter d k hz hy).trans (D.face_step _ hy hz')

theorem sigma_iter (u : V) (a : H.neighborSet u) (k : ℕ) :
    (D.σ u)^[k] a = (D.dirs u).next^[k] a := by
  have : (⇑(D.σ u) : H.neighborSet u → H.neighborSet u) = (D.dirs u).next := by
    funext x; rfl
  rw [this]

end PDraw

theorem maximal_triangular {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H)
    (hV : 3 ≤ Fintype.card V)
    (hMax : ∀ M : SimpleGraph V, H ≤ M → WilliamsonShmoys.HasPlanarDrawingOn M → M = H) :
    ∃ (F : Type) (instF : Fintype F),
      Nonempty (@WilliamsonShmoys.TriangularMap V ‹Fintype V› H F instF) := by
  obtain ⟨D⟩ := exists_pdraw hH
  have hmax' : ∀ x y : V, x ≠ y → ¬ H.Adj x y → ∀ A : Set ℂ, CArc A (D.pos x) (D.pos y) →
      (∀ q ∈ A, q ∈ D.K → q = D.pos x ∨ q = D.pos y) → False := by
    intro x y hxy hnadj A hA hAK
    have hdr := drawable_add D hxy hA hAK
    have heq := hMax _ le_sup_left hdr
    have : (H ⊔ SimpleGraph.edge x y).Adj x y := by
      rw [SimpleGraph.sup_adj]; right; rw [SimpleGraph.edge_adj]; exact ⟨Or.inl ⟨rfl, rfl⟩, hxy⟩
    rw [heq] at this
    exact hnadj this
  haveI : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hconn := D.connected_of_max hmax'
  refine triangular_of_rot H D.σ ?_ hconn hV ?_ ?_
  · intro u a b
    obtain ⟨k, hk⟩ := (D.dirs u).transitive a b
    exact ⟨k, by rw [D.sigma_iter]; exact hk⟩
  · intro d k hne
    by_contra hnadj
    obtain ⟨z, hz⟩ := D.exists_cornerPt d
    obtain ⟨z', hz'⟩ := D.exists_cornerPt (D.phi^[k] d)
    have hsf := D.face_iter d k hz hz'
    have hpne : D.pos d.fst ≠ D.pos (D.phi^[k] d).fst := fun h => hne (D.pos_inj h).symm
    obtain ⟨l, -, -, hl, hlK, -, -⟩ := face_arc D.isClosed_K (D.pos_mem_K _) (D.pos_mem_K _)
      (D.cornerPt_sees hz) (D.cornerPt_sees hz') hsf hpne
    exact hmax' _ _ (Ne.symm hne) hnadj _ hl hlK
  · intro d hdist h02 h13
    exact D.crossing d hdist h02 h13

end WSPlanar
end


