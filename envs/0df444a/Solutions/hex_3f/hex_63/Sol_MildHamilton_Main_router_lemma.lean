-- Prove2me | solution 1 for MildHamilton.Main.router_lemma
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:36:30.619725+00:00
-- url     : https://prove2.me/submissions/30cfbec1-080b-4ee6-8062-50178d894a7e

import Mathlib
import Definitions.hex_69.hex_7e.Def_MildHamilton_Main_Spectral
import Definitions.hex_8b.hex_99.Def_MildHamilton_Main_Assembly
import Definitions.hex_12.hex_08.Def_MildHamilton_Main_Router
import Theorems.hex_ed.hex_b7.Thm_MildHamilton_Main_lemma_3_1
import Theorems.hex_5b.hex_2b.Thm_MildHamilton_Main_lemma_4_6
import Theorems.hex_98.hex_0a.Thm_MildHamilton_Main_comparator_of_cycle
import Theorems.hex_2d.hex_5f.Thm_MildHamilton_Main_router_add_comparator
import Theorems.hex_49.hex_c8.Thm_MildHamilton_Main_router_extend

open MildHamilton.Main

namespace MHx_RL

lemma mem_interior_of {V : Type*} {l : List V} {u v x : V} (hh : l.head? = some u)
    (hl : l.getLast? = some v) (hx : x ∈ l) (hxu : x ≠ u) (hxv : x ≠ v) : x ∈ MildHamilton.Main.interior l := by
  cases l with
  | nil => simp at hh
  | cons h t =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    have hxt : x ∈ t := by
      rcases List.mem_cons.mp hx with h' | h'
      · exact absurd h' hxu
      · exact h'
    have hne : t ≠ [] := by rintro rfl; simp at hxt
    unfold MildHamilton.Main.interior
    simp only [List.tail_cons]
    have hlast : t.getLast hne = v := by
      rw [List.getLast?_cons, List.getLast?_eq_some_getLast hne] at hl
      simpa using hl
    have := List.dropLast_append_getLast hne
    rw [← this] at hxt
    rcases List.mem_append.mp hxt with h' | h'
    · exact h'
    · simp at h'; exact absurd (h'.trans hlast) hxv

lemma mem_of_mem_interior {V : Type*} {l : List V} {x : V} (hx : x ∈ MildHamilton.Main.interior l) : x ∈ l := by
  unfold MildHamilton.Main.interior at hx
  exact List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)

lemma ne_of_mem_interior {V : Type*} {l : List V} {u v x : V} (hn : l.Nodup)
    (hh : l.head? = some u) (hl : l.getLast? = some v) (hx : x ∈ MildHamilton.Main.interior l) : x ≠ u ∧ x ≠ v := by
  cases l with
  | nil => simp at hh
  | cons h t =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    unfold MildHamilton.Main.interior at hx
    simp only [List.tail_cons] at hx
    have hxt : x ∈ t := List.mem_of_mem_dropLast hx
    have hne : t ≠ [] := by rintro rfl; simp at hxt
    have hlast : t.getLast hne = v := by
      rw [List.getLast?_cons, List.getLast?_eq_some_getLast hne] at hl
      simpa using hl
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact (List.nodup_cons.mp hn).1 hxt
    · rintro rfl
      have hn' : t.Nodup := (List.nodup_cons.mp hn).2
      have := List.dropLast_append_getLast hne
      rw [← this, hlast] at hn'
      exact (List.nodup_append.mp hn').2.2 _ hx _ (List.mem_singleton_self _) rfl

lemma mem_cases_of_rpath {V : Type*} {r : V → V → Prop} {l : List V} {u v x : V}
    (hp : IsRPath r u v l) (hx : x ∈ l) : x = u ∨ x = v ∨ x ∈ MildHamilton.Main.interior l := by
  by_cases h1 : x = u
  · exact Or.inl h1
  by_cases h2 : x = v
  · exact Or.inr (Or.inl h2)
  exact Or.inr (Or.inr (mem_interior_of hp.2.2.1 hp.2.2.2 hx h1 h2))

lemma rpath_mono {V : Type*} {r s : V → V → Prop} (hrs : ∀ x y, r x y → s x y) {u v : V}
    {l : List V} (h : IsRPath r u v l) : IsRPath s u v l :=
  ⟨h.1.imp (fun {a b} hab => hrs a b hab), h.2⟩

lemma walk_rpath {V : Type*} {G : SimpleGraph V} {u v : V} (P : G.Walk u v) (hP : P.IsPath) :
    IsRPath G.Adj u v P.support := by
  refine ⟨P.isChain_adj_support, hP.support_nodup, ?_, ?_⟩
  · cases P <;> simp
  · rw [List.getLast?_eq_some_getLast P.support_ne_nil, P.getLast_support]

lemma interior_walk_sub {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (P : G.Walk u v) (hP : P.IsPath) {x : V} (hx : x ∈ MildHamilton.Main.interior P.support) :
    x ∈ internalVerts P := by
  have hr := walk_rpath P hP
  obtain ⟨h1, h2⟩ := ne_of_mem_interior hr.2.1 hr.2.2.1 hr.2.2.2 hx
  unfold internalVerts
  classical
  have hm := mem_of_mem_interior hx
  convert (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, List.mem_toFinset.mpr hm⟩⟩)

lemma nbr_mono {V : Type*} (G : SimpleGraph V) (v : V) {X Y : Finset V} (h : X ⊆ Y) :
    nbrCount G v X ≤ nbrCount G v Y := by
  classical
  unfold nbrCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma nbr_graph_mono {V : Type*} (G H : SimpleGraph V) (hGH : ∀ u v, G.Adj u v → H.Adj u v)
    (v : V) (X : Finset V) : nbrCount G v X ≤ nbrCount H v X := by
  classical
  unfold nbrCount
  exact Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hGH _ _ hx.2⟩)

open Classical in
lemma deg_induce {V : Type*} (H : SimpleGraph V) (R : Finset V) (x : V) (hx : x ∈ R) :
    (H.induce (R : Set V)).degree ⟨x, hx⟩ = nbrCount H x R := by
  unfold nbrCount
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ => (y : V)) ?_ ?_ ?_
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    simp only [Finset.mem_filter]
    exact ⟨y.2, by simpa using hy⟩
  · intro y1 _ y2 _ h
    exact Subtype.ext h
  · intro y hy
    simp only [Finset.mem_filter] at hy
    refine ⟨⟨y, hy.1⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    simpa using hy.2

open Classical in
lemma cutDense_of_on {V : Type*} [Fintype V] (H F : SimpleGraph V)
    (hFH : ∀ u v, F.Adj u v → H.Adj u v) (R : Finset V) (p : ℝ) (h : CutDenseOn F R p) :
    IsCutDense (H.induce (R : Set V)) p := by
  intro S
  set S' : Finset V := S.map (Function.Embedding.subtype _) with hS'
  have hS'R : S' ⊆ R := by
    intro y hy
    rw [hS', Finset.mem_map] at hy
    obtain ⟨z, _, rfl⟩ := hy
    exact z.2
  have hc1 : S'.card = S.card := by rw [hS', Finset.card_map]
  have hc2 : ((R \ S').card : ℝ) = (Fintype.card (R : Set V) : ℝ) - S.card := by
    rw [Finset.card_sdiff_of_subset hS'R, hc1]
    have : S.card ≤ Fintype.card (R : Set V) := Finset.card_le_univ S
    rw [Nat.cast_sub (by simpa using (show S.card ≤ R.card by simpa using this))]
    simp
  have key := h S' hS'R
  rw [hc1, hc2] at key
  have gen : ∀ T : Finset (R : Set V), (∀ w, w ∉ S → w ∈ T) →
      ((S' ×ˢ (R \ S')).filter fun e => F.Adj e.1 e.2).card ≤
        ((H.induce (R : Set V)).interedges S T).card := by
    intro T hT
    have hsub : ((S' ×ˢ (R \ S')).filter fun e => F.Adj e.1 e.2) ⊆
        ((H.induce (R : Set V)).interedges S T).image
          (fun e => ((e.1 : V), (e.2 : V))) := by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff] at he
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := he
      rw [hS', Finset.mem_map] at h1
      obtain ⟨z, hz, hze⟩ := h1
      rw [Finset.mem_image]
      refine ⟨(z, ⟨e.2, h2⟩), ?_, ?_⟩
      · rw [SimpleGraph.interedges, Rel.mk_mem_interedges_iff]
        refine ⟨hz, ?_, ?_⟩
        · apply hT
          intro hw
          apply h3
          rw [hS', Finset.mem_map]
          exact ⟨_, hw, rfl⟩
        · simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply]
          have := hFH _ _ h4
          simp only [Function.Embedding.subtype_apply] at hze
          rw [hze]
          exact this
      · simp only [Function.Embedding.subtype_apply] at hze
        rw [hze]
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  suffices H' : ∀ T : Finset (R : Set V), (∀ w, w ∈ T ↔ w ∉ S) →
      p * (S.card : ℝ) * (T.card : ℝ) ≤ (((H.induce (R : Set V)).interedges S T).card : ℝ) by
    apply H'
    intro w
    convert Finset.mem_compl (s := S) (a := w)
  intro T hT
  have hTc : (T.card : ℝ) = (Fintype.card (R : Set V) : ℝ) - S.card := by
    have hu : T ∪ S = Finset.univ := by
      ext w; simp only [Finset.mem_union, Finset.mem_univ, iff_true, hT]; tauto
    have hd : Disjoint T S := by
      rw [Finset.disjoint_left]; intro w hw; exact (hT w).mp hw
    have := Finset.card_union_of_disjoint hd
    rw [hu, Finset.card_univ] at this
    rw [this]; push_cast; ring
  rw [hTc]
  refine key.trans ?_
  exact_mod_cast gen _ (fun w hw => (hT w).mpr hw)

lemma paths_wrap {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (R : Finset V)
    (p γ β : ℝ) (Idx : Finset (ℕ × V × V))
    (h3 : 3 ≤ R.card) (hcd : IsCutDense (H.induce (R : Set V)) p)
    (hΔ : 0 < inducedMaxDegree H R) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hγΔ : γ * (inducedMaxDegree H R : ℝ) ≤ p * (R.card : ℝ))
    (hout : ∀ i ∈ Idx, i.2.1 ∉ R ∧ i.2.2 ∉ R) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hmult : ∀ x : V, (Idx.filter (fun i => i.2.1 = x)).card +
      (Idx.filter (fun i => i.2.2 = x)).card ≤ 10)
    (hdegT : ∀ i ∈ Idx, β * (inducedMaxDegree H R : ℝ) ≤ (nbrCount H i.2.1 R : ℝ) ∧
      β * (inducedMaxDegree H R : ℝ) ≤ (nbrCount H i.2.2 R : ℝ))
    (hdegR : ∀ v ∈ R, (nbrCount H v (Idx.image (fun i => i.2.1) ∪ Idx.image (fun i => i.2.2)) : ℝ) ≤
      β * γ ^ 2 * (inducedMaxDegree H R : ℝ) /
        (Classical.choose lemma_3_1 * Real.log (2 * (R.card : ℝ)))) :
    ∃ Q : ℕ × V × V → List V, (∀ i ∈ Idx, IsRPath H.Adj i.2.1 i.2.2 (Q i)) ∧
      (∀ i ∈ Idx, ∀ x ∈ MildHamilton.Main.interior (Q i), x ∈ R) ∧
      (∀ i ∈ Idx, ∀ j ∈ Idx, i ≠ j →
        List.Disjoint (MildHamilton.Main.interior (Q i)) (MildHamilton.Main.interior (Q j))) := by
  obtain ⟨_, hC⟩ := Classical.choose_spec lemma_3_1
  let e : Fin Idx.card ≃ Idx := Idx.equivFin.symm
  let a : Fin Idx.card → V := fun i => (e i).1.2.1
  let b : Fin Idx.card → V := fun i => (e i).1.2.2
  have hTsub : ∀ x : V, (∃ i, a i = x) ∨ (∃ i, b i = x) →
      x ∈ Idx.image (fun i => i.2.1) ∪ Idx.image (fun i => i.2.2) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_image]
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl ⟨(e i).1, (e i).2, rfl⟩
    · exact Or.inr ⟨(e i).1, (e i).2, rfl⟩
  obtain ⟨P, hP1, hP2, hP3, -⟩ := hC V H R p γ β Idx.card a b _ h3 hcd hΔ hγ0 hγ1 hγΔ
    (fun i => hout _ (e i).2) rfl hβ0 hβ1
    (by
        intro x
        refine le_trans (add_le_add ?_ ?_) (hmult x)
        · refine Finset.card_le_card_of_injOn (fun i => (e i).1) ?_ ?_
          · intro i hi
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
            simp only [Finset.coe_filter, Set.mem_ofPred_eq]
            exact ⟨(e i).2, hi⟩
          · intro i _ j _ hij
            exact e.injective (Subtype.ext hij)
        · refine Finset.card_le_card_of_injOn (fun i => (e i).1) ?_ ?_
          · intro i hi
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
            simp only [Finset.coe_filter, Set.mem_ofPred_eq]
            exact ⟨(e i).2, hi⟩
          · intro i _ j _ hij
            exact e.injective (Subtype.ext hij))
    (by
        intro x hx
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact (hdegT _ (e i).2).1
        · exact (hdegT _ (e i).2).2)
    (by
        intro v hv
        refine le_trans ?_ (hdegR v hv)
        exact_mod_cast nbr_mono H v (fun x hx => hTsub x (by
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
          exact hx)))
  refine ⟨fun x => if hx : x ∈ Idx then (P (e.symm ⟨x, hx⟩)).support else [], ?_, ?_, ?_⟩
  · intro i hi
    simp only [hi, dite_true]
    have h := walk_rpath _ (hP1 (e.symm ⟨i, hi⟩))
    have ha : a (e.symm ⟨i, hi⟩) = i.2.1 := by simp [a]
    have hb : b (e.symm ⟨i, hi⟩) = i.2.2 := by simp [b]
    have hgen : ∀ {u v u' v' : V} (l : List V), IsRPath H.Adj u v l → u = u' → v = v' →
        IsRPath H.Adj u' v' l := by
      intro u v u' v' l h1 h2 h3; subst h2; subst h3; exact h1
    exact hgen _ h ha hb
  · intro i hi x hx
    simp only [hi, dite_true] at hx
    exact hP2 _ (interior_walk_sub _ (hP1 _) hx)
  · intro i hi j hj hij x hx1 hx2
    simp only [hi, hj, dite_true] at hx1 hx2
    have hne : e.symm ⟨i, hi⟩ ≠ e.symm ⟨j, hj⟩ := by
      intro h
      apply hij
      have := congrArg Subtype.val (e.symm.injective h)
      exact this
    exact Finset.disjoint_left.mp (hP3 _ _ hne) (interior_walk_sub _ (hP1 _) hx1)
      (interior_walk_sub _ (hP1 _) hx2)


lemma template_of_cycle {V : Type*} [DecidableEq V] (G : SimpleGraph V) {u : V} (w : G.Walk u u)
    (hw : w.IsCycle) (he : Even w.length) :
    ∃ (Pv : Finset (V × V)) (α1 α2 β1 β2 : V),
      (α1 ∈ w.support ∧ α2 ∈ w.support ∧ β1 ∈ w.support ∧ β2 ∈ w.support) ∧
      (α1 ≠ α2 ∧ α1 ≠ β1 ∧ α1 ≠ β2 ∧ α2 ≠ β1 ∧ α2 ≠ β2 ∧ β1 ≠ β2) ∧
      (∀ e ∈ Pv, e.1 ∈ w.support ∧ e.2 ∈ w.support ∧ e.1 ≠ β1) ∧
      (∀ e ∈ Pv, ∀ e' ∈ Pv, e.1 = e'.1 → e = e') ∧
      (∀ e ∈ Pv, ∀ e' ∈ Pv, e.2 = e'.2 → e = e') ∧
      ∀ Q : V × V → List V, (∀ e ∈ Pv, IsRPath G.Adj e.1 e.2 (Q e)) →
        (∀ e ∈ Pv, ∀ x ∈ MildHamilton.Main.interior (Q e), x ∉ w.support) →
        (∀ e ∈ Pv, ∀ e' ∈ Pv, e ≠ e' →
          List.Disjoint (MildHamilton.Main.interior (Q e)) (MildHamilton.Main.interior (Q e'))) →
        IsComparator G.Adj (w.support.toFinset ∪ Pv.biUnion fun e => (Q e).toFinset)
          {α1, α2} {β1, β2} := by
  set L := w.length with hL
  have h3 := hw.three_le_length
  have h4 : 4 ≤ L := by obtain ⟨m, hm⟩ := he; omega
  haveI : NeZero L := ⟨by omega⟩
  obtain ⟨P, a1, a2, b1, b2, h12, h13, h14, h23, h24, h34, hpair, huniv⟩ :=
    comparator_of_cycle L he h4
  let c : Fin L → V := fun i => w.getVert i
  have hcinj : Function.Injective c := by
    intro i j hij
    exact Fin.ext (hw.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) hij)
  have hcadj : ∀ i : Fin L, G.Adj (c i) (c (finRotate L i)) := by
    intro i
    have hv : ((finRotate L i : Fin L) : ℕ) = ((i : ℕ) + 1) % L := by
      rw [finRotate_apply, Fin.val_add]
      simp [Fin.val_one', Nat.add_mod]
    have hadj := w.adj_getVert_succ (i := i) i.isLt
    simp only [c, hv]
    by_cases hi : (i : ℕ) + 1 < L
    · rw [Nat.mod_eq_of_lt hi]; exact hadj
    · have : (i : ℕ) + 1 = L := by omega
      rw [this, Nat.mod_self, SimpleGraph.Walk.getVert_zero]
      rw [this] at hadj
      have hgl : w.getVert L = u := w.getVert_length
      rw [hgl] at hadj
      exact hadj
  have hsupp : ∀ x, x ∈ w.support ↔ ∃ i : Fin L, c i = x := by
    intro x
    constructor
    · intro hx
      obtain ⟨n, hn, hnl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
      by_cases hnL : n < L
      · exact ⟨⟨n, hnL⟩, hn⟩
      · refine ⟨⟨0, by omega⟩, ?_⟩
        have : n = L := by omega
        simp only [c]
        rw [SimpleGraph.Walk.getVert_zero, ← hn, this, hL, SimpleGraph.Walk.getVert_length]
    · rintro ⟨i, rfl⟩
      exact w.getVert_mem_support _
  have himg : w.support.toFinset = Finset.univ.image c := by
    ext x
    simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    exact hsupp x
  have hcm : ∀ i, c i ∈ w.support := fun i => (hsupp _).mpr ⟨i, rfl⟩
  have hdist : ∀ i j, i ≠ j → c i ≠ c j := fun i j h h' => h (hcinj h')
  obtain ⟨hP1, hP2⟩ := hpair
  refine ⟨P.image (fun e => (c e.1, c e.2)), c a1, c a2, c b1, c b2,
    ⟨hcm _, hcm _, hcm _, hcm _⟩,
    ⟨hdist _ _ h12, hdist _ _ h13, hdist _ _ h14, hdist _ _ h23, hdist _ _ h24, hdist _ _ h34⟩,
    ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [Finset.mem_image] at he
    obtain ⟨e0, he0, rfl⟩ := he
    obtain ⟨-, -, hb, -, -⟩ := hP1 e0 he0
    refine ⟨hcm _, hcm _, ?_⟩
    intro h
    apply hb
    rw [hcinj h]
    simp
  · intro e he e' he' h
    simp only [Finset.mem_image] at he he'
    obtain ⟨e0, he0, rfl⟩ := he
    obtain ⟨e1, he1, rfl⟩ := he'
    have h01 : e0.1 = e1.1 := hcinj h
    obtain ⟨-, ha, hb, -, -⟩ := hP1 e0 he0
    obtain ⟨f, -, hf⟩ := hP2 e0.1 ha hb
    have := (hf e0 ⟨he0, Or.inl rfl⟩).trans (hf e1 ⟨he1, Or.inl h01.symm⟩).symm
    rw [this]
  · intro e he e' he' h
    simp only [Finset.mem_image] at he he'
    obtain ⟨e0, he0, rfl⟩ := he
    obtain ⟨e1, he1, rfl⟩ := he'
    have h01 : e0.2 = e1.2 := hcinj h
    obtain ⟨-, -, -, ha, hb⟩ := hP1 e0 he0
    obtain ⟨f, -, hf⟩ := hP2 e0.2 ha hb
    have := (hf e0 ⟨he0, Or.inr rfl⟩).trans (hf e1 ⟨he1, Or.inr h01.symm⟩).symm
    rw [this]
  · intro Q hQ1 hQ2 hQ3
    have key := huniv G.Adj (fun x y h => h.symm) c hcinj hcadj (fun e => Q (c e.1, c e.2))
      (fun e he => hQ1 _ (Finset.mem_image_of_mem _ he))
      (fun e he x hx hxr => hQ2 _ (Finset.mem_image_of_mem _ he) x hx (by
        obtain ⟨i, rfl⟩ := hxr; exact hcm i))
      (fun e he e' he' hne => hQ3 _ (Finset.mem_image_of_mem _ he) _
        (Finset.mem_image_of_mem _ he') (by
          intro h
          apply hne
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (hcinj h.1) (hcinj h.2)))
    rw [himg, Finset.image_biUnion]
    exact key


lemma assemble {V : Type*} [DecidableEq V] (r : V → V → Prop) (k : ℕ) (hk : 2 ≤ k)
    (R : Finset V) (Cyc : ℕ → Finset V) (Pv : ℕ → Finset (V × V))
    (α1 α2 β1 β2 a b af bf : ℕ → V) (Idx : Finset (ℕ × V × V)) (Q : ℕ × V × V → List V)
    (hCR : ∀ j < k - 1, Disjoint (Cyc j) R)
    (hCC : ∀ j < k - 1, ∀ j' < k - 1, j ≠ j' → Disjoint (Cyc j) (Cyc j'))
    (haR : ∀ i < k, a i ∉ R) (hbR : ∀ i < k, b i ∉ R)
    (haC : ∀ i < k, ∀ j < k - 1, a i ∉ Cyc j) (hbC : ∀ i < k, ∀ j < k - 1, b i ∉ Cyc j)
    (hab : ∀ i < k, ∀ i' < k, a i ≠ b i')
    (hainj : ∀ i < k, ∀ i' < k, a i = a i' → i = i')
    (hbinj : ∀ i < k, ∀ i' < k, b i = b i' → i = i')
    (hterm : ∀ j < k - 1, α1 j ∈ Cyc j ∧ α2 j ∈ Cyc j ∧ β1 j ∈ Cyc j ∧ β2 j ∈ Cyc j)
    (hdist : ∀ j < k - 1, α1 j ≠ α2 j ∧ α1 j ≠ β1 j ∧ α1 j ≠ β2 j ∧ α2 j ≠ β1 j ∧
      α2 j ≠ β2 j ∧ β1 j ≠ β2 j)
    (hPv : ∀ j < k - 1, ∀ e ∈ Pv j, e.1 ∈ Cyc j ∧ e.2 ∈ Cyc j ∧ e.1 ≠ β1 j)
    (hcomp : ∀ j < k - 1, ∀ Q' : V × V → List V, (∀ e ∈ Pv j, IsRPath r e.1 e.2 (Q' e)) →
      (∀ e ∈ Pv j, ∀ x ∈ MildHamilton.Main.interior (Q' e), x ∉ Cyc j) →
      (∀ e ∈ Pv j, ∀ e' ∈ Pv j, e ≠ e' →
        List.Disjoint (MildHamilton.Main.interior (Q' e)) (MildHamilton.Main.interior (Q' e'))) →
      IsComparator r (Cyc j ∪ (Pv j).biUnion fun e => (Q' e).toFinset) {α1 j, α2 j} {β1 j, β2 j})
    (haf : ∀ i, af i = if i < k - 1 then α2 i else α1 (k - 2))
    (hbf : ∀ i, bf i = if i = 0 then β1 0 else β2 (i - 1))
    (hIdxP : ∀ j < k - 1, ∀ e ∈ Pv j, (j, e) ∈ Idx)
    (hIdxC : ∀ j, 1 ≤ j → j < k - 1 → (j, β1 j, α1 (j - 1)) ∈ Idx)
    (hIdxA : ∀ i < k, (k - 1 + i, a i, af i) ∈ Idx)
    (hIdxB : ∀ i < k, (2 * k - 1 + i, bf i, b i) ∈ Idx)
    (hQ1 : ∀ y ∈ Idx, IsRPath r y.2.1 y.2.2 (Q y))
    (hQ2 : ∀ y ∈ Idx, ∀ x ∈ MildHamilton.Main.interior (Q y), x ∈ R)
    (hQ3 : ∀ y ∈ Idx, ∀ y' ∈ Idx, y ≠ y' →
      List.Disjoint (MildHamilton.Main.interior (Q y)) (MildHamilton.Main.interior (Q y'))) :
    ∃ W : Finset V, (∀ x ∈ W, (∃ j < k - 1, x ∈ Cyc j) ∨ x ∈ R ∨ (∃ i < k, x = a i) ∨
      (∃ i < k, x = b i)) ∧
      IsHamiltonRouter r W ((Finset.range k).image a) ((Finset.range k).image b) := by
  -- the set of vertices used before time `τ`
  obtain ⟨O, hO⟩ : ∃ O : ℕ → V → Prop, ∀ τ x, O τ x ↔
      ((∃ j < k - 1, j < τ ∧ x ∈ Cyc j) ∨ (∃ i < k, k - 1 + i < τ ∧ x = a i) ∨
        (∃ i < k, 2 * k - 1 + i < τ ∧ x = b i) ∨
        (∃ y ∈ Idx, y.1 < τ ∧ x ∈ MildHamilton.Main.interior (Q y))) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have hCuniq : ∀ j < k - 1, ∀ j' < k - 1, ∀ x, x ∈ Cyc j → x ∈ Cyc j' → j = j' := by
    intro j hj j' hj' x hx hx'
    by_contra hne
    exact Finset.disjoint_left.mp (hCC j hj j' hj' hne) hx hx'
  have hCRx : ∀ j < k - 1, ∀ x, x ∈ Cyc j → x ∉ R := fun j hj x hx hxR =>
    Finset.disjoint_left.mp (hCR j hj) hx hxR
  have Omono : ∀ τ τ' x, τ ≤ τ' → O τ x → O τ' x := by
    intro τ τ' x hle h
    rw [hO] at h ⊢
    rcases h with ⟨j, hj, h1, h2⟩ | ⟨i, hi, h1, h2⟩ | ⟨i, hi, h1, h2⟩ | ⟨y, hy, h1, h2⟩
    · exact Or.inl ⟨j, hj, by omega, h2⟩
    · exact Or.inr (Or.inl ⟨i, hi, by omega, h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, by omega, h2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨y, hy, by omega, h2⟩))
  have Ocyc : ∀ τ j x, j < k - 1 → j < τ → x ∈ Cyc j → O τ x := fun τ j x hj hjt hx =>
    (hO τ x).mpr (Or.inl ⟨j, hj, hjt, hx⟩)
  have Oint : ∀ τ y x, y ∈ Idx → y.1 < τ → x ∈ MildHamilton.Main.interior (Q y) → O τ x :=
    fun τ y x hy hyt hx => (hO τ x).mpr (Or.inr (Or.inr (Or.inr ⟨y, hy, hyt, hx⟩)))
  -- fresh interiors
  have fresh : ∀ τ y x, y ∈ Idx → y.1 = τ → x ∈ MildHamilton.Main.interior (Q y) → ¬ O τ x := by
    intro τ y x hy hyt hx hOx
    have hxR := hQ2 y hy x hx
    rw [hO] at hOx
    rcases hOx with ⟨j, hj, -, h2⟩ | ⟨i, hi, -, rfl⟩ | ⟨i, hi, -, rfl⟩ | ⟨y', hy', h1, h2⟩
    · exact hCRx j hj x h2 hxR
    · exact haR i hi hxR
    · exact hbR i hi hxR
    · exact hQ3 y hy y' hy' (by rintro rfl; omega) hx h2
  -- fresh cycles
  have freshC : ∀ τ x, τ < k - 1 → x ∈ Cyc τ → ¬ O τ x := by
    intro τ x hτ hx hOx
    rw [hO] at hOx
    rcases hOx with ⟨j, hj, h1, h2⟩ | ⟨i, hi, -, rfl⟩ | ⟨i, hi, -, rfl⟩ | ⟨y', hy', h1, h2⟩
    · exact absurd (hCuniq j hj τ hτ x h2 hx) (by omega)
    · exact haC i hi τ hτ hx
    · exact hbC i hi τ hτ hx
    · exact hCRx τ hτ x hx (hQ2 y' hy' x h2)
  -- the comparator at `j` and its vertex set
  have hK : ∀ j < k - 1, IsComparator r (Cyc j ∪ (Pv j).biUnion fun e => (Q (j, e)).toFinset)
      {α1 j, α2 j} {β1 j, β2 j} := by
    intro j hj
    refine hcomp j hj (fun e => Q (j, e)) (fun e he => hQ1 _ (hIdxP j hj e he))
      (fun e he x hx hxC => hCRx j hj x hxC (hQ2 _ (hIdxP j hj e he) x hx))
      (fun e he e' he' hne => hQ3 _ (hIdxP j hj e he) _ (hIdxP j hj e' he')
        (by intro h; apply hne; simp only [Prod.mk.injEq] at h; exact h.2))
  have hKmem : ∀ j < k - 1, ∀ x ∈ (Cyc j ∪ (Pv j).biUnion fun e => (Q (j, e)).toFinset),
      x ∈ Cyc j ∨ ∃ e ∈ Pv j, x ∈ MildHamilton.Main.interior (Q (j, e)) := by
    intro j hj x hx
    rw [Finset.mem_union, Finset.mem_biUnion] at hx
    rcases hx with hx | ⟨e, he, hx⟩
    · exact Or.inl hx
    · rw [List.mem_toFinset] at hx
      rcases mem_cases_of_rpath (hQ1 _ (hIdxP j hj e he)) hx with h | h | h
      · exact Or.inl (h ▸ (hPv j hj e he).1)
      · exact Or.inl (h ▸ (hPv j hj e he).2.1)
      · exact Or.inr ⟨e, he, h⟩
  -- Stage 1: the chain of comparators
  have stage1 : ∀ m, m < k - 1 → ∃ W : Finset V,
      IsHamiltonRouter r W (insert (α1 m) ((Finset.range (m + 1)).image α2))
        (insert (β1 0) ((Finset.range (m + 1)).image β2)) ∧ ∀ x ∈ W, O (m + 1) x := by
    intro m
    induction m with
    | zero =>
      intro h0
      refine ⟨Cyc 0 ∪ (Pv 0).biUnion fun e => (Q (0, e)).toFinset, ?_, ?_⟩
      · have := (hK 0 h0).1
        simpa using this
      · intro x hx
        rcases hKmem 0 h0 x hx with h | ⟨e, he, h⟩
        · exact Ocyc 1 0 x h0 (by omega) h
        · exact Oint 1 _ x (hIdxP 0 h0 e he) (by simp) h
    | succ m ih =>
      intro hm
      obtain ⟨W, hR, hW⟩ := ih (by omega)
      have hm1 : m < k - 1 := by omega
      have hIC := hIdxC (m + 1) (by omega) hm
      simp only [Nat.add_sub_cancel] at hIC
      have hl := hQ1 _ hIC
      simp only at hl
      have hWK : Disjoint W (Cyc (m + 1) ∪ (Pv (m + 1)).biUnion fun e => (Q (m + 1, e)).toFinset) := by
        rw [Finset.disjoint_left]
        intro x hxW hxK
        rcases hKmem (m + 1) hm x hxK with h | ⟨e, he, h⟩
        · exact freshC (m + 1) x hm h (hW x hxW)
        · exact fresh (m + 1) _ x (hIdxP _ hm e he) rfl h (hW x hxW)
      have key := router_add_comparator r W _ _ _ (α1 (m + 1)) (α2 (m + 1)) (β1 (m + 1))
        (β2 (m + 1)) (α1 m) hR (hK (m + 1) hm) hWK (Finset.mem_insert_self _ _) _ hl
        (by
          intro x hx hx1 hx2
          have hxi := mem_interior_of hl.2.2.1 hl.2.2.2 hx hx1 hx2
          refine ⟨fun hxW => fresh (m + 1) _ x hIC rfl hxi (hW x hxW), ?_⟩
          intro hxK
          have hxR := hQ2 _ hIC x hxi
          rcases hKmem (m + 1) hm x hxK with h | ⟨e, he, h⟩
          · exact hCRx _ hm x h hxR
          · refine hQ3 _ hIC _ (hIdxP _ hm e he) ?_ hxi h
            intro heq
            simp only [Prod.mk.injEq] at heq
            exact (hPv _ hm e he).2.2 (by rw [← heq.2]))
      refine ⟨W ∪ (Cyc (m + 1) ∪ (Pv (m + 1)).biUnion fun e => (Q (m + 1, e)).toFinset) ∪
        (Q (m + 1, β1 (m + 1), α1 m)).toFinset, ?_, ?_⟩
      · have hA : insert (α1 (m + 1)) (insert (α2 (m + 1))
            ((insert (α1 m) ((Finset.range (m + 1)).image α2)).erase (α1 m))) =
            insert (α1 (m + 1)) ((Finset.range (m + 1 + 1)).image α2) := by
          have hnot : α1 m ∉ (Finset.range (m + 1)).image α2 := by
            simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
            intro j hj hj'
            by_cases hjm : j = m
            · subst hjm; exact (hdist j hm1).1 hj'.symm
            · exact hjm (hCuniq j (by omega) m hm1 _ (hterm j (by omega)).2.1
                (hj' ▸ (hterm m hm1).1))
          rw [Finset.erase_insert hnot, Finset.range_add_one (n := m + 1), Finset.image_insert]
        have hB : insert (β2 (m + 1)) (insert (β1 0) ((Finset.range (m + 1)).image β2)) =
            insert (β1 0) ((Finset.range (m + 1 + 1)).image β2) := by
          rw [Finset.range_add_one (n := m + 1), Finset.image_insert, Finset.insert_comm]
        rw [hA, hB] at key
        exact key
      · intro x hx
        rw [Finset.mem_union, Finset.mem_union, List.mem_toFinset] at hx
        rcases hx with (hx | hx) | hx
        · exact Omono _ _ x (by omega) (hW x hx)
        · rcases hKmem (m + 1) hm x hx with h | ⟨e, he, h⟩
          · exact Ocyc _ (m + 1) x hm (by omega) h
          · exact Oint _ _ x (hIdxP _ hm e he) (by simp) h
        · rcases mem_cases_of_rpath hl hx with h | h | h
          · exact Ocyc _ (m + 1) x hm (by omega) (h ▸ (hterm _ hm).2.2.1)
          · exact Ocyc _ m x hm1 (by omega) (h ▸ (hterm _ hm1).1)
          · exact Oint _ _ x hIC (by simp) h
  obtain ⟨W1, hR1, hW1⟩ := stage1 (k - 2) (by omega)
  have hk2 : k - 2 + 1 = k - 1 := by omega
  rw [hk2] at hR1 hW1
  have haf_mem : ∀ i < k, ∃ j < k - 1, af i ∈ Cyc j := by
    intro i hi; rw [haf]; split_ifs with h
    · exact ⟨i, h, (hterm i h).2.1⟩
    · exact ⟨k - 2, by omega, (hterm (k - 2) (by omega)).1⟩
  have hbf_mem : ∀ i < k, ∃ j < k - 1, bf i ∈ Cyc j := by
    intro i hi; rw [hbf]; split_ifs with h
    · exact ⟨0, by omega, (hterm 0 (by omega)).2.2.1⟩
    · exact ⟨i - 1, by omega, (hterm (i - 1) (by omega)).2.2.2⟩
  have hafinj : ∀ i < k, ∀ i' < k, af i = af i' → i = i' := by
    intro i hi i' hi' h
    rw [haf, haf] at h
    split_ifs at h with h1 h2 h2
    · exact hCuniq i h1 i' h2 _ (hterm i h1).2.1 (by rw [h]; exact (hterm i' h2).2.1)
    · exfalso
      have := hCuniq i h1 (k - 2) (by omega) _ (hterm i h1).2.1
        (by rw [h]; exact (hterm (k - 2) (by omega)).1)
      subst this
      exact (hdist _ h1).1 h.symm
    · exfalso
      have := hCuniq i' h2 (k - 2) (by omega) _ (hterm i' h2).2.1
        (by rw [← h]; exact (hterm (k - 2) (by omega)).1)
      subst this
      exact (hdist _ h2).1 h
    · omega
  have hbfinj : ∀ i < k, ∀ i' < k, bf i = bf i' → i = i' := by
    intro i hi i' hi' h
    rw [hbf, hbf] at h
    split_ifs at h with h1 h2 h2
    · omega
    · exfalso
      have := hCuniq 0 (by omega) (i' - 1) (by omega) _ (hterm 0 (by omega)).2.2.1
        (by rw [h]; exact (hterm (i' - 1) (by omega)).2.2.2)
      rw [← this] at h
      exact (hdist 0 (by omega)).2.2.2.2.2 h
    · exfalso
      have := hCuniq 0 (by omega) (i - 1) (by omega) _ (hterm 0 (by omega)).2.2.1
        (by rw [← h]; exact (hterm (i - 1) (by omega)).2.2.2)
      rw [← this] at h
      exact (hdist 0 (by omega)).2.2.2.2.2 h.symm
    · have := hCuniq (i - 1) (by omega) (i' - 1) (by omega) _ (hterm (i - 1) (by omega)).2.2.2
        (by rw [h]; exact (hterm (i' - 1) (by omega)).2.2.2)
      omega
  have stage2 : ∀ i, i ≤ k → ∃ W : Finset V,
      IsHamiltonRouter r W ((Finset.range i).image a ∪ (Finset.Ico i k).image af)
        (insert (β1 0) ((Finset.range (k - 1)).image β2)) ∧ ∀ x ∈ W, O (k - 1 + i) x := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨W1, ?_, by simpa using hW1⟩
      have hA : (Finset.range 0).image a ∪ (Finset.Ico 0 k).image af =
          insert (α1 (k - 2)) ((Finset.range (k - 1)).image α2) := by
        ext x
        simp only [Finset.range_zero, Finset.image_empty, Finset.empty_union, Finset.mem_image,
          Finset.mem_Ico, Finset.mem_insert, Finset.mem_range]
        constructor
        · rintro ⟨i, ⟨-, hi⟩, rfl⟩
          rw [haf]; split_ifs with h
          · exact Or.inr ⟨i, h, rfl⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact ⟨k - 1, ⟨by omega, by omega⟩, by rw [haf]; simp⟩
          · exact ⟨j, ⟨by omega, by omega⟩, by rw [haf]; simp [hj]⟩
      rw [hA]; exact hR1
    | succ i ih =>
      intro hi
      obtain ⟨W, hR, hW⟩ := ih (by omega)
      have hik : i < k := by omega
      have hIA := hIdxA i hik
      have hl := hQ1 _ hIA
      simp only at hl
      have key := (router_extend r W _ _ hR).1 (af i) (a i) _
        (by
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
          exact Or.inr ⟨i, ⟨le_refl _, hik⟩, rfl⟩) hl
        (by
          intro x hx hx2 hxW
          have hOx := hW x hxW
          rcases mem_cases_of_rpath hl hx with h | h | h
          · subst h
            rw [hO] at hOx
            rcases hOx with ⟨j, hj, -, h2⟩ | ⟨i', hi', h1, h2⟩ | ⟨i', hi', -, h2⟩ |
              ⟨y', hy', -, h2⟩
            · exact haC i hik j hj h2
            · exact absurd (hainj i hik i' hi' h2) (by omega)
            · exact hab i hik i' hi' h2
            · exact haR i hik (hQ2 y' hy' _ h2)
          · exact hx2 h
          · exact fresh _ _ x hIA rfl h hOx)
      refine ⟨W ∪ (Q (k - 1 + i, a i, af i)).toFinset, ?_, ?_⟩
      · have hA : insert (a i) (((Finset.range i).image a ∪ (Finset.Ico i k).image af).erase
            (af i)) = (Finset.range (i + 1)).image a ∪ (Finset.Ico (i + 1) k).image af := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union, Finset.mem_image,
            Finset.mem_range, Finset.mem_Ico]
          constructor
          · rintro (rfl | ⟨hx, (⟨i', hi', rfl⟩ | ⟨i', ⟨hi1, hi2⟩, rfl⟩)⟩)
            · exact Or.inl ⟨i, by omega, rfl⟩
            · exact Or.inl ⟨i', by omega, rfl⟩
            · rcases Nat.eq_or_lt_of_le hi1 with h | h
              · subst h; exact absurd rfl hx
              · exact Or.inr ⟨i', ⟨h, hi2⟩, rfl⟩
          · rintro (⟨i', hi', rfl⟩ | ⟨i', ⟨hi1, hi2⟩, rfl⟩)
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | h
              · refine Or.inr ⟨?_, Or.inl ⟨i', h, rfl⟩⟩
                intro hc
                obtain ⟨j, hj, hjm⟩ := haf_mem i hik
                exact haC i' (by omega) j hj (by rw [hc]; exact hjm)
              · exact Or.inl (by rw [h])
            · refine Or.inr ⟨?_, Or.inr ⟨i', ⟨by omega, hi2⟩, rfl⟩⟩
              intro hc
              have := hafinj i' hi2 i hik hc
              omega
        rw [hA] at key
        exact key
      · intro x hx
        rw [Finset.mem_union, List.mem_toFinset] at hx
        rcases hx with hx | hx
        · exact Omono _ _ x (by omega) (hW x hx)
        · rcases mem_cases_of_rpath hl hx with h | h | h
          · exact (hO _ x).mpr (Or.inr (Or.inl ⟨i, hik, by omega, h⟩))
          · obtain ⟨j, hj, hjm⟩ := haf_mem i hik
            exact Ocyc _ j x hj (by omega) (by rw [h]; exact hjm)
          · exact Oint _ _ x hIA (by simp only; omega) h
  obtain ⟨W2, hR2, hW2⟩ := stage2 k le_rfl
  simp only [Finset.Ico_self, Finset.image_empty, Finset.union_empty] at hR2
  have stage3 : ∀ i, i ≤ k → ∃ W : Finset V,
      IsHamiltonRouter r W ((Finset.range k).image a)
        ((Finset.Ico i k).image bf ∪ (Finset.range i).image b) ∧
        ∀ x ∈ W, O (2 * k - 1 + i) x := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨W2, ?_, fun x hx => Omono _ _ x (by omega) (hW2 x hx)⟩
      have hB : (Finset.Ico 0 k).image bf ∪ (Finset.range 0).image b =
          insert (β1 0) ((Finset.range (k - 1)).image β2) := by
        ext x
        simp only [Finset.range_zero, Finset.image_empty, Finset.union_empty, Finset.mem_image,
          Finset.mem_Ico, Finset.mem_insert, Finset.mem_range]
        constructor
        · rintro ⟨i, ⟨-, hi⟩, rfl⟩
          rw [hbf]; split_ifs with h
          · exact Or.inl rfl
          · exact Or.inr ⟨i - 1, by omega, rfl⟩
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact ⟨0, ⟨le_rfl, by omega⟩, by rw [hbf]; simp⟩
          · exact ⟨j + 1, ⟨by omega, by omega⟩, by rw [hbf]; simp⟩
      rw [hB]; exact hR2
    | succ i ih =>
      intro hi
      obtain ⟨W, hR, hW⟩ := ih (by omega)
      have hik : i < k := by omega
      have hIB := hIdxB i hik
      have hl := hQ1 _ hIB
      simp only at hl
      have key := (router_extend r W _ _ hR).2 (bf i) (b i) _
        (by
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
          exact Or.inl ⟨i, ⟨le_refl _, hik⟩, rfl⟩) hl
        (by
          intro x hx hx2 hxW
          have hOx := hW x hxW
          rcases mem_cases_of_rpath hl hx with h | h | h
          · exact hx2 h
          · subst h
            rw [hO] at hOx
            rcases hOx with ⟨j, hj, -, h2⟩ | ⟨i', hi', -, h2⟩ | ⟨i', hi', h1, h2⟩ |
              ⟨y', hy', -, h2⟩
            · exact hbC i hik j hj h2
            · exact hab i' hi' i hik h2.symm
            · exact absurd (hbinj i hik i' hi' h2) (by omega)
            · exact hbR i hik (hQ2 y' hy' _ h2)
          · exact fresh _ _ x hIB rfl h hOx)
      refine ⟨W ∪ (Q (2 * k - 1 + i, bf i, b i)).toFinset, ?_, ?_⟩
      · have hB : insert (b i) (((Finset.Ico i k).image bf ∪ (Finset.range i).image b).erase
            (bf i)) = (Finset.Ico (i + 1) k).image bf ∪ (Finset.range (i + 1)).image b := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union, Finset.mem_image,
            Finset.mem_range, Finset.mem_Ico]
          constructor
          · rintro (rfl | ⟨hx, (⟨i', ⟨hi1, hi2⟩, rfl⟩ | ⟨i', hi', rfl⟩)⟩)
            · exact Or.inr ⟨i, by omega, rfl⟩
            · rcases Nat.eq_or_lt_of_le hi1 with h | h
              · subst h; exact absurd rfl hx
              · exact Or.inl ⟨i', ⟨h, hi2⟩, rfl⟩
            · exact Or.inr ⟨i', by omega, rfl⟩
          · rintro (⟨i', ⟨hi1, hi2⟩, rfl⟩ | ⟨i', hi', rfl⟩)
            · refine Or.inr ⟨?_, Or.inl ⟨i', ⟨by omega, hi2⟩, rfl⟩⟩
              intro hc
              have := hbfinj i' hi2 i hik hc
              omega
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | h
              · refine Or.inr ⟨?_, Or.inr ⟨i', h, rfl⟩⟩
                intro hc
                obtain ⟨j, hj, hjm⟩ := hbf_mem i hik
                exact hbC i' (by omega) j hj (by rw [hc]; exact hjm)
              · exact Or.inl (by rw [h])
        rw [hB] at key
        exact key
      · intro x hx
        rw [Finset.mem_union, List.mem_toFinset] at hx
        rcases hx with hx | hx
        · exact Omono _ _ x (by omega) (hW x hx)
        · rcases mem_cases_of_rpath hl hx with h | h | h
          · obtain ⟨j, hj, hjm⟩ := hbf_mem i hik
            exact Ocyc _ j x hj (by omega) (by rw [h]; exact hjm)
          · exact (hO _ x).mpr (Or.inr (Or.inr (Or.inl ⟨i, hik, by omega, h⟩)))
          · exact Oint _ _ x hIB (by simp only; omega) h
  obtain ⟨W3, hR3, hW3⟩ := stage3 k le_rfl
  simp only [Finset.Ico_self, Finset.image_empty, Finset.empty_union] at hR3
  refine ⟨W3, ?_, hR3⟩
  intro x hx
  have := hW3 x hx
  rw [hO] at this
  rcases this with ⟨j, hj, -, h2⟩ | ⟨i, hi, -, h2⟩ | ⟨i, hi, -, h2⟩ | ⟨y', hy', -, h2⟩
  · exact Or.inl ⟨j, hj, h2⟩
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, h2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, h2⟩))
  · exact Or.inr (Or.inl (hQ2 y' hy' x h2))




lemma deg_induce' {V : Type*} (H : SimpleGraph V) (R : Finset V) (x : V) (hx : x ∈ R)
    [Fintype ((H.induce (R : Set V)).neighborSet ⟨x, hx⟩)] :
    (H.induce (R : Set V)).degree ⟨x, hx⟩ = nbrCount H x R := by
  classical
  convert deg_induce H R x hx

lemma nbr_le_of {V : Type*} (G H : SimpleGraph V) (v : V) (X Y : Finset V)
    (h : ∀ x ∈ X, G.Adj v x → x ∈ Y ∧ H.Adj v x) : nbrCount G v X ≤ nbrCount H v Y := by
  classical
  unfold nbrCount
  refine Finset.card_le_card ?_
  intro x hx
  simp only [Finset.mem_filter] at hx ⊢
  exact h x hx.1 hx.2

lemma enum_finset {V : Type*} (A : Finset V) (x0 : V) :
    ∃ f : ℕ → V, (∀ i < A.card, f i ∈ A) ∧ (∀ i < A.card, ∀ i' < A.card, f i = f i' → i = i') ∧
      ∀ x ∈ A, ∃ i < A.card, f i = x := by
  refine ⟨fun i => A.toList.getD i x0, ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < A.toList.length := by rw [Finset.length_toList]; exact hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    exact Finset.mem_toList.mp (List.getElem_mem hi')
  · intro i hi i' hi' h
    have hi1 : i < A.toList.length := by rw [Finset.length_toList]; exact hi
    have hi2 : i' < A.toList.length := by rw [Finset.length_toList]; exact hi'
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
      List.getElem?_eq_getElem hi2, Option.getD_some] at h
    exact (List.Nodup.getElem_inj_iff (Finset.nodup_toList A)).mp h
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hx)
    refine ⟨i, by rw [Finset.length_toList] at hi; exact hi, ?_⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

lemma cycles_data {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (RC : Finset V) (k : ℕ) (DC : ℝ) (hk : 2 ≤ k) (hDC : 134 ≤ DC)
    (hdeg : ∀ x ∈ RC, 3 / 4 * DC ≤ (nbrCount G x RC : ℝ) ∧ (nbrCount G x RC : ℝ) ≤ 5 / 4 * DC)
    (hkRC : (k : ℝ) ≤ RC.card / (100 * Real.log RC.card)) :
    ∃ (Cyc : ℕ → Finset V) (Pv : ℕ → Finset (V × V)) (α1 α2 β1 β2 : ℕ → V),
      (∀ j < k - 1, Cyc j ⊆ RC) ∧
      (∀ j < k - 1, ∀ j' < k - 1, j ≠ j' → Disjoint (Cyc j) (Cyc j')) ∧
      (∀ j < k - 1, α1 j ∈ Cyc j ∧ α2 j ∈ Cyc j ∧ β1 j ∈ Cyc j ∧ β2 j ∈ Cyc j) ∧
      (∀ j < k - 1, α1 j ≠ α2 j ∧ α1 j ≠ β1 j ∧ α1 j ≠ β2 j ∧ α2 j ≠ β1 j ∧
        α2 j ≠ β2 j ∧ β1 j ≠ β2 j) ∧
      (∀ j < k - 1, ∀ e ∈ Pv j, e.1 ∈ Cyc j ∧ e.2 ∈ Cyc j ∧ e.1 ≠ β1 j) ∧
      (∀ j < k - 1, ∀ e ∈ Pv j, ∀ e' ∈ Pv j, e.1 = e'.1 → e = e') ∧
      (∀ j < k - 1, ∀ e ∈ Pv j, ∀ e' ∈ Pv j, e.2 = e'.2 → e = e') ∧
      (∀ j < k - 1, ∀ Q' : V × V → List V, (∀ e ∈ Pv j, IsRPath G.Adj e.1 e.2 (Q' e)) →
        (∀ e ∈ Pv j, ∀ x ∈ MildHamilton.Main.interior (Q' e), x ∉ Cyc j) →
        (∀ e ∈ Pv j, ∀ e' ∈ Pv j, e ≠ e' →
          List.Disjoint (MildHamilton.Main.interior (Q' e)) (MildHamilton.Main.interior (Q' e'))) →
        IsComparator G.Adj (Cyc j ∪ (Pv j).biUnion fun e => (Q' e).toFinset)
          {α1 j, α2 j} {β1 j, β2 j}) := by
  have hRC2 : 2 ≤ RC.card := by
    by_contra hlt
    push Not at hlt
    have hlog : Real.log (RC.card : ℝ) = 0 := by
      interval_cases h : RC.card <;> simp
    rw [hlog, mul_zero, div_zero] at hkRC
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  obtain ⟨x0, hx0⟩ : RC.Nonempty := Finset.card_pos.mp (by omega)
  haveI : Nonempty (RC : Set V) := ⟨⟨x0, hx0⟩⟩
  have hcard : Fintype.card (RC : Set V) = RC.card := by simp
  obtain ⟨t, u, cyc, ht, hcyc, hdisj⟩ := lemma_4_6 (G.induce (RC : Set V)) (3 / 4 * DC)
    (by linarith)
    (by
      obtain ⟨v, hv⟩ := (G.induce (RC : Set V)).exists_minimal_degree_vertex
      rw [hv, deg_induce' G RC v.1 v.2]
      exact (hdeg v.1 v.2).1)
    (by
      obtain ⟨v, hv⟩ := (G.induce (RC : Set V)).exists_maximal_degree_vertex
      rw [hv, deg_induce' G RC v.1 v.2]
      linarith [(hdeg v.1 v.2).2])
  rw [hcard] at ht
  have hkt : k ≤ t := by exact_mod_cast hkRC.trans ht
  let f : (G.induce (RC : Set V)) →g G := (SimpleGraph.Embedding.induce (G := G) (RC : Set V)).toHom
  have hf : Function.Injective f := Subtype.val_injective
  let w : ∀ i : Fin t, G.Walk (f (u i)) (f (u i)) := fun i => (cyc i).map f
  have hw : ∀ i, (w i).IsCycle := fun i => (hcyc i).1.map hf
  have hwe : ∀ i, Even (w i).length := fun i => by
    rw [show w i = (cyc i).map f from rfl, SimpleGraph.Walk.length_map]; exact (hcyc i).2.1
  have hsupp : ∀ i, ∀ x, x ∈ (w i).support ↔ ∃ y ∈ (cyc i).support, y.1 = x := by
    intro i x
    rw [show w i = (cyc i).map f from rfl, SimpleGraph.Walk.support_map, List.mem_map]
    constructor <;> rintro ⟨y, hy, rfl⟩ <;> exact ⟨y, hy, rfl⟩
  have htmp := fun i => template_of_cycle G (w i) (hw i) (hwe i)
  choose Pv' α1' α2' β1' β2' hT using htmp
  let F : ℕ → Fin t := fun j => if h : j < t then ⟨j, h⟩ else ⟨0, by omega⟩
  have hF : ∀ j, j < t → ((F j : Fin t) : ℕ) = j := by
    intro j hj; simp only [F, dif_pos hj]
  refine ⟨fun j => (w (F j)).support.toFinset, fun j => Pv' (F j), fun j => α1' (F j),
    fun j => α2' (F j), fun j => β1' (F j), fun j => β2' (F j), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j _ x hx
    rw [List.mem_toFinset, hsupp] at hx
    obtain ⟨y, -, rfl⟩ := hx
    exact y.2
  · intro j hj j' hj' hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [List.mem_toFinset, hsupp] at hx hx'
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨y', hy', hyy⟩ := hx'
    have hne' : F j ≠ F j' := by
      intro h
      apply hne
      have := congrArg Fin.val h
      rw [hF j (by omega), hF j' (by omega)] at this
      exact this
    have : y' = y := Subtype.ext hyy
    subst this
    exact hdisj _ _ hne' hy hy'
  · intro j _
    obtain ⟨h1, -⟩ := hT (F j)
    simp only [List.mem_toFinset]
    exact h1
  · intro j _
    exact (hT (F j)).2.1
  · intro j _ e he
    obtain ⟨-, -, h3, -⟩ := hT (F j)
    simp only [List.mem_toFinset]
    exact h3 e he
  · intro j _ e he e' he'
    exact (hT (F j)).2.2.2.1 e he e' he'
  · intro j _ e he e' he'
    exact (hT (F j)).2.2.2.2.1 e he e' he'
  · intro j _ Q' h1 h2 h3
    refine (hT (F j)).2.2.2.2.2 Q' h1 (fun e he x hx hx' => h2 e he x hx ?_) h3
    rw [List.mem_toFinset]; exact hx'




lemma H_facts {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (RU RV : Finset V)
    (DU δ : ℝ) (hGP : GoodPair G RU RV DU δ) (hRU2 : 2 ≤ RU.card) :
    ∃ H : SimpleGraph V, (∀ u v, H.Adj u v → G.Adj u v) ∧
      IsCutDense (H.induce ((RU ∪ RV : Finset V) : Set V)) (δ * DU / (5 * (RU.card : ℝ))) ∧
      (inducedMaxDegree H (RU ∪ RV) : ℝ) ≤ (1 + δ / 100) * DU ∧
      (1 - δ / 100) * DU ≤ (inducedMaxDegree H (RU ∪ RV) : ℝ) ∧
      (∀ x, x ∉ RU ∪ RV → (1 - δ / 100) * DU ≤ (nbrCount H x (RU ∪ RV) : ℝ)) ∧
      (RU ∪ RV).card = 2 * RU.card := by
  obtain ⟨hdisj, hcard, hcut, hdeg⟩ := hGP
  let H : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ ¬(u ∈ RU ∧ v ∈ RU) ∧ ¬(u ∈ RV ∧ v ∈ RV)
      symm := ⟨fun u v h => ⟨h.1.symm, fun h' => h.2.1 ⟨h'.2, h'.1⟩,
        fun h' => h.2.2 ⟨h'.2, h'.1⟩⟩⟩
      loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
  have hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ ¬(u ∈ RU ∧ v ∈ RU) ∧ ¬(u ∈ RV ∧ v ∈ RV) :=
    fun _ _ => Iff.rfl
  have hlo : ∀ v X, X = RU ∨ X = RV → DU - δ / 100 * DU ≤ (nbrCount G v X : ℝ) := by
    intro v X hX
    rcases hX with rfl | rfl
    · linarith [(abs_le.mp (hdeg v).1).1]
    · linarith [(abs_le.mp (hdeg v).2).1]
  have hup : ∀ v X, X = RU ∨ X = RV → (nbrCount G v X : ℝ) ≤ DU + δ / 100 * DU := by
    intro v X hX
    rcases hX with rfl | rfl
    · linarith [(abs_le.mp (hdeg v).1).2]
    · linarith [(abs_le.mp (hdeg v).2).2]
  have hnRU : ∀ x, x ∈ RU → x ∉ RV := fun x h1 h2 => Finset.disjoint_left.mp hdisj h1 h2
  have hupR : ∀ x ∈ RU ∪ RV, (nbrCount H x (RU ∪ RV) : ℝ) ≤ DU + δ / 100 * DU := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · refine le_trans ?_ (hup x RV (Or.inr rfl))
      exact_mod_cast nbr_le_of H G x _ _ (fun y hy hxy => by
        rw [hH] at hxy
        refine ⟨?_, hxy.1⟩
        rcases Finset.mem_union.mp hy with hy | hy
        · exact absurd ⟨hx, hy⟩ hxy.2.1
        · exact hy)
    · refine le_trans ?_ (hup x RU (Or.inl rfl))
      exact_mod_cast nbr_le_of H G x _ _ (fun y hy hxy => by
        rw [hH] at hxy
        refine ⟨?_, hxy.1⟩
        rcases Finset.mem_union.mp hy with hy | hy
        · exact hy
        · exact absurd ⟨hx, hy⟩ hxy.2.2)
  have hΔeq : ∃ v : ((RU ∪ RV : Finset V) : Set V),
      inducedMaxDegree H (RU ∪ RV) = nbrCount H v.1 (RU ∪ RV) := by
    classical
    obtain ⟨x0, hx0⟩ : RU.Nonempty := Finset.card_pos.mp (by omega)
    haveI : Nonempty ((RU ∪ RV : Finset V) : Set V) := ⟨⟨x0, Finset.mem_union_left _ hx0⟩⟩
    unfold inducedMaxDegree
    obtain ⟨v, hv⟩ := (H.induce ((RU ∪ RV : Finset V) : Set V)).exists_maximal_degree_vertex
    refine ⟨v, ?_⟩
    rw [← deg_induce' H (RU ∪ RV) v.1 v.2]
    convert hv
  have hΔge : ∀ x (hx : x ∈ RU ∪ RV), nbrCount H x (RU ∪ RV) ≤ inducedMaxDegree H (RU ∪ RV) := by
    classical
    intro x hx
    unfold inducedMaxDegree
    rw [← deg_induce' H (RU ∪ RV) x hx]
    convert (H.induce ((RU ∪ RV : Finset V) : Set V)).degree_le_maxDegree ⟨x, hx⟩
  refine ⟨H, fun u v h => h.1, ?_, ?_, ?_, ?_, ?_⟩
  · refine cutDense_of_on H (bipGraph G RU RV) ?_ _ _ hcut
    intro u v h
    obtain ⟨h1, h2⟩ := h
    refine ⟨h1, ?_, ?_⟩
    · rintro ⟨hu, hv⟩
      rcases h2 with ⟨-, hv'⟩ | ⟨hu', -⟩
      · exact hnRU v hv hv'
      · exact hnRU u hu hu'
    · rintro ⟨hu, hv⟩
      rcases h2 with ⟨hu', -⟩ | ⟨-, hv'⟩
      · exact hnRU u hu' hu
      · exact hnRU v hv' hv
  · obtain ⟨v, hv⟩ := hΔeq
    rw [hv]
    have := hupR v.1 v.2
    linarith
  · obtain ⟨x0, hx0⟩ : RU.Nonempty := Finset.card_pos.mp (by omega)
    have h1 := hΔge x0 (Finset.mem_union_left _ hx0)
    have h2 : nbrCount G x0 RV ≤ nbrCount H x0 (RU ∪ RV) :=
      nbr_le_of G H x0 _ _ (fun y hy hxy => ⟨Finset.mem_union_right _ hy,
        (hH _ _).mpr ⟨hxy, fun h => hnRU y h.2 hy, fun h => hnRU x0 hx0 h.1⟩⟩)
    have h3 := hlo x0 RV (Or.inr rfl)
    have : (nbrCount G x0 RV : ℝ) ≤ inducedMaxDegree H (RU ∪ RV) := by exact_mod_cast h2.trans h1
    linarith
  · intro x hx
    have hxU : x ∉ RU := fun h => hx (Finset.mem_union_left _ h)
    have hxV : x ∉ RV := fun h => hx (Finset.mem_union_right _ h)
    have h2 : nbrCount G x RU ≤ nbrCount H x (RU ∪ RV) :=
      nbr_le_of G H x _ _ (fun y hy hxy => ⟨Finset.mem_union_left _ hy,
        (hH _ _).mpr ⟨hxy, fun h => hxU h.1, fun h => hxV h.1⟩⟩)
    have h3 := hlo x RU (Or.inl rfl)
    have : (nbrCount G x RU : ℝ) ≤ nbrCount H x (RU ∪ RV) := by exact_mod_cast h2
    linarith
  · rw [Finset.card_union_of_disjoint hdisj, ← hcard]; ring




lemma afbf_facts {V : Type*} (k : ℕ) (hk : 2 ≤ k) (Cyc : ℕ → Finset V)
    (α1 α2 β1 β2 af bf : ℕ → V)
    (hCC : ∀ j < k - 1, ∀ j' < k - 1, j ≠ j' → Disjoint (Cyc j) (Cyc j'))
    (hterm : ∀ j < k - 1, α1 j ∈ Cyc j ∧ α2 j ∈ Cyc j ∧ β1 j ∈ Cyc j ∧ β2 j ∈ Cyc j)
    (hdist : ∀ j < k - 1, α1 j ≠ α2 j ∧ α1 j ≠ β1 j ∧ α1 j ≠ β2 j ∧ α2 j ≠ β1 j ∧
      α2 j ≠ β2 j ∧ β1 j ≠ β2 j)
    (haf : ∀ i, af i = if i < k - 1 then α2 i else α1 (k - 2))
    (hbf : ∀ i, bf i = if i = 0 then β1 0 else β2 (i - 1)) :
    (∀ i < k, ∃ j < k - 1, af i ∈ Cyc j) ∧ (∀ i < k, ∃ j < k - 1, bf i ∈ Cyc j) ∧
    (∀ i < k, ∀ i' < k, af i = af i' → i = i') ∧ (∀ i < k, ∀ i' < k, bf i = bf i' → i = i') := by
  have hCuniq : ∀ j < k - 1, ∀ j' < k - 1, ∀ x, x ∈ Cyc j → x ∈ Cyc j' → j = j' := by
    intro j hj j' hj' x hx hx'
    by_contra hne
    exact Finset.disjoint_left.mp (hCC j hj j' hj' hne) hx hx'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi; rw [haf]; split_ifs with h
    · exact ⟨i, h, (hterm i h).2.1⟩
    · exact ⟨k - 2, by omega, (hterm (k - 2) (by omega)).1⟩
  · intro i hi; rw [hbf]; split_ifs with h
    · exact ⟨0, by omega, (hterm 0 (by omega)).2.2.1⟩
    · exact ⟨i - 1, by omega, (hterm (i - 1) (by omega)).2.2.2⟩
  · intro i hi i' hi' h
    rw [haf, haf] at h
    split_ifs at h with h1 h2 h2
    · exact hCuniq i h1 i' h2 _ (hterm i h1).2.1 (by rw [h]; exact (hterm i' h2).2.1)
    · exfalso
      have := hCuniq i h1 (k - 2) (by omega) _ (hterm i h1).2.1
        (by rw [h]; exact (hterm (k - 2) (by omega)).1)
      subst this
      exact (hdist _ h1).1 h.symm
    · exfalso
      have := hCuniq i' h2 (k - 2) (by omega) _ (hterm i' h2).2.1
        (by rw [← h]; exact (hterm (k - 2) (by omega)).1)
      subst this
      exact (hdist _ h2).1 h
    · omega
  · intro i hi i' hi' h
    rw [hbf, hbf] at h
    split_ifs at h with h1 h2 h2
    · omega
    · exfalso
      have := hCuniq 0 (by omega) (i' - 1) (by omega) _ (hterm 0 (by omega)).2.2.1
        (by rw [h]; exact (hterm (i' - 1) (by omega)).2.2.2)
      rw [← this] at h
      exact (hdist 0 (by omega)).2.2.2.2.2 h
    · exfalso
      have := hCuniq 0 (by omega) (i - 1) (by omega) _ (hterm 0 (by omega)).2.2.1
        (by rw [← h]; exact (hterm (i - 1) (by omega)).2.2.2)
      rw [← this] at h
      exact (hdist 0 (by omega)).2.2.2.2.2 h.symm
    · have := hCuniq (i - 1) (by omega) (i' - 1) (by omega) _ (hterm (i - 1) (by omega)).2.2.2
        (by rw [h]; exact (hterm (i' - 1) (by omega)).2.2.2)
      omega

lemma card_filter_union4 {α : Type*} [DecidableEq α] (G1 G2 G3 G4 : Finset α) (p : α → Prop)
    [DecidablePred p]
    (h1 : ∀ y ∈ G1, ∀ y' ∈ G1, p y → p y' → y = y') (h2 : ∀ y ∈ G2, ∀ y' ∈ G2, p y → p y' → y = y')
    (h3 : ∀ y ∈ G3, ∀ y' ∈ G3, p y → p y' → y = y') (h4 : ∀ y ∈ G4, ∀ y' ∈ G4, p y → p y' → y = y') :
    ((G1 ∪ G2 ∪ G3 ∪ G4).filter p).card ≤ 4 := by
  have c : ∀ G : Finset α, (∀ y ∈ G, ∀ y' ∈ G, p y → p y' → y = y') → (G.filter p).card ≤ 1 := by
    intro G hG
    rw [Finset.card_le_one]
    intro y hy y' hy'
    rw [Finset.mem_filter] at hy hy'
    exact hG y hy.1 y' hy'.1 hy.2 hy'.2
  rw [Finset.filter_union, Finset.filter_union, Finset.filter_union]
  have e1 := Finset.card_union_le ((G1.filter p ∪ G2.filter p) ∪ G3.filter p) (G4.filter p)
  have e2 := Finset.card_union_le (G1.filter p ∪ G2.filter p) (G3.filter p)
  have e3 := Finset.card_union_le (G1.filter p) (G2.filter p)
  have := c G1 h1; have := c G2 h2; have := c G3 h3; have := c G4 h4
  omega

lemma idx_mult {V : Type*} [DecidableEq V] (k : ℕ) (Cyc : ℕ → Finset V) (Pv : ℕ → Finset (V × V))
    (α1 α2 β1 β2 aa bb af bf : ℕ → V) (G1 G2 G3 G4 : Finset (ℕ × V × V))
    (mem1 : ∀ y ∈ G1, ∃ j < k - 1, ∃ e ∈ Pv j, y = (j, e))
    (mem2 : ∀ y ∈ G2, ∃ j, 1 ≤ j ∧ j < k - 1 ∧ y = (j, β1 j, α1 (j - 1)))
    (mem3 : ∀ y ∈ G3, ∃ i < k, y = (k - 1 + i, aa i, af i))
    (mem4 : ∀ y ∈ G4, ∃ i < k, y = (2 * k - 1 + i, bf i, bb i))
    (hCuniq : ∀ j < k - 1, ∀ j' < k - 1, ∀ x, x ∈ Cyc j → x ∈ Cyc j' → j = j')
    (hPv : ∀ j < k - 1, ∀ e ∈ Pv j, e.1 ∈ Cyc j ∧ e.2 ∈ Cyc j ∧ e.1 ≠ β1 j)
    (hinj1 : ∀ j < k - 1, ∀ e ∈ Pv j, ∀ e' ∈ Pv j, e.1 = e'.1 → e = e')
    (hinj2 : ∀ j < k - 1, ∀ e ∈ Pv j, ∀ e' ∈ Pv j, e.2 = e'.2 → e = e')
    (hterm : ∀ j < k - 1, α1 j ∈ Cyc j ∧ α2 j ∈ Cyc j ∧ β1 j ∈ Cyc j ∧ β2 j ∈ Cyc j)
    (haa2 : ∀ i < k, ∀ i' < k, aa i = aa i' → i = i')
    (hbb2 : ∀ i < k, ∀ i' < k, bb i = bb i' → i = i')
    (hafinj : ∀ i < k, ∀ i' < k, af i = af i' → i = i')
    (hbfinj : ∀ i < k, ∀ i' < k, bf i = bf i' → i = i') :
    ∀ x : V, ((G1 ∪ G2 ∪ G3 ∪ G4).filter (fun i => i.2.1 = x)).card +
      ((G1 ∪ G2 ∪ G3 ∪ G4).filter (fun i => i.2.2 = x)).card ≤ 10 := by
  intro x
  have f1 : ∀ y ∈ G1, ∀ y' ∈ G1, (fun i : ℕ × V × V => i.2.1 = x) y →
      (fun i : ℕ × V × V => i.2.1 = x) y' → y = y' := by
    intro y hy y' hy' h h'
    obtain ⟨j, hj, e, he, rfl⟩ := mem1 y hy
    obtain ⟨j', hj', e', he', rfl⟩ := mem1 y' hy'
    simp only at h h'
    have hjj := hCuniq j hj j' hj' _ (hPv j hj e he).1 (by rw [h, ← h']; exact (hPv j' hj' e' he').1)
    subst hjj
    rw [hinj1 j hj e he e' he' (h.trans h'.symm)]
  have f2 : ∀ y ∈ G2, ∀ y' ∈ G2, (fun i : ℕ × V × V => i.2.1 = x) y →
      (fun i : ℕ × V × V => i.2.1 = x) y' → y = y' := by
    intro y hy y' hy' h h'
    obtain ⟨j, hj1, hj2, rfl⟩ := mem2 y hy
    obtain ⟨j', hj1', hj2', rfl⟩ := mem2 y' hy'
    simp only at h h'
    have hjj := hCuniq j hj2 j' hj2' _ (hterm j hj2).2.2.1
      (by rw [h, ← h']; exact (hterm j' hj2').2.2.1)
    subst hjj; rfl
  have f3 : ∀ y ∈ G3, ∀ y' ∈ G3, (fun i : ℕ × V × V => i.2.1 = x) y →
      (fun i : ℕ × V × V => i.2.1 = x) y' → y = y' := by
    intro y hy y' hy' h h'
    obtain ⟨i, hi, rfl⟩ := mem3 y hy
    obtain ⟨i', hi', rfl⟩ := mem3 y' hy'
    simp only at h h'
    rw [haa2 i hi i' hi' (h.trans h'.symm)]
  have f4 : ∀ y ∈ G4, ∀ y' ∈ G4, (fun i : ℕ × V × V => i.2.1 = x) y →
      (fun i : ℕ × V × V => i.2.1 = x) y' → y = y' := by
    intro y hy y' hy' h h'
    obtain ⟨i, hi, rfl⟩ := mem4 y hy
    obtain ⟨i', hi', rfl⟩ := mem4 y' hy'
    simp only at h h'
    rw [hbfinj i hi i' hi' (h.trans h'.symm)]
  have s1 : ∀ y ∈ G1, ∀ y' ∈ G1, (fun i : ℕ × V × V => i.2.2 = x) y →
      (fun i : ℕ × V × V => i.2.2 = x) y' → y = y' := by
    intro y hy y' hy' h h'
    obtain ⟨j, hj, e, he, rfl⟩ := mem1 y hy
    obtain ⟨j', hj', e', he', rfl⟩ := mem1 y' hy'
    simp only at h h'
    have hjj := hCuniq j hj j' hj' _ (hPv j hj e he).2.1
      (by rw [h, ← h']; exact (hPv j' hj' e' he').2.1)
    subst hjj
    rw [hinj2 j hj e he e' he' (h.trans h'.symm)]
  have s2 : ∀ y ∈ G2, ∀ y' ∈ G2, (fun i : ℕ × V × V => i.2.2 = x) y →
      (fun i : ℕ × V × V => i.2.2 = x) y' → y = y' := by
    intro y hy y' hy' h h'
    obtain ⟨j, hj1, hj2, rfl⟩ := mem2 y hy
    obtain ⟨j', hj1', hj2', rfl⟩ := mem2 y' hy'
    simp only at h h'
    have hjj := hCuniq (j - 1) (by omega) (j' - 1) (by omega) _ (hterm (j - 1) (by omega)).1
      (by rw [h, ← h']; exact (hterm (j' - 1) (by omega)).1)
    have : j = j' := by omega
    subst this; rfl
  have s3 : ∀ y ∈ G3, ∀ y' ∈ G3, (fun i : ℕ × V × V => i.2.2 = x) y →
      (fun i : ℕ × V × V => i.2.2 = x) y' → y = y' := by
    intro y hy y' hy' h h'
    obtain ⟨i, hi, rfl⟩ := mem3 y hy
    obtain ⟨i', hi', rfl⟩ := mem3 y' hy'
    simp only at h h'
    rw [hafinj i hi i' hi' (h.trans h'.symm)]
  have s4 : ∀ y ∈ G4, ∀ y' ∈ G4, (fun i : ℕ × V × V => i.2.2 = x) y →
      (fun i : ℕ × V × V => i.2.2 = x) y' → y = y' := by
    intro y hy y' hy' h h'
    obtain ⟨i, hi, rfl⟩ := mem4 y hy
    obtain ⟨i', hi', rfl⟩ := mem4 y' hy'
    simp only at h h'
    rw [hbb2 i hi i' hi' (h.trans h'.symm)]
  have e1 := card_filter_union4 G1 G2 G3 G4 (fun i => i.2.1 = x) f1 f2 f3 f4
  have e2 := card_filter_union4 G1 G2 G3 G4 (fun i => i.2.2 = x) s1 s2 s3 s4
  omega

lemma real_gamma (δ DU Δ c : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hDU : 0 < DU) (hc : 0 < c)
    (hΔ : Δ ≤ (1 + δ / 100) * DU) : δ / 3 * Δ ≤ δ * DU / (5 * c) * (2 * c) := by
  have e : δ * DU / (5 * c) * (2 * c) = 2 / 5 * δ * DU := by
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]; ring
  rw [e]
  have := mul_le_mul_of_nonneg_left hΔ (by positivity : (0 : ℝ) ≤ δ / 3)
  have h2 : δ / 3 * ((1 + δ / 100) * DU) ≤ 2 / 5 * δ * DU := by
    nlinarith [mul_nonneg (mul_nonneg hδ0.le hDU.le) (show (0 : ℝ) ≤ 1 / 15 - δ / 300 by linarith)]
  linarith

lemma real_degR (C δ DU Δ NH N Lr Ln : ℝ) (hC : 0 < C) (hδ0 : 0 < δ) (hNH : NH ≤ N) (hNH0 : 0 ≤ NH)
    (hL0 : 0 < Lr) (hLn : Lr ≤ Ln) (hlow : N * Ln ≤ 1 / (19 * C) * δ ^ 2 * DU)
    (hΔ : 18 * DU ≤ 19 * Δ) : NH ≤ 1 / 2 * (δ / 3) ^ 2 * Δ / (C * Lr) := by
  have hN0 : 0 ≤ N := hNH0.trans hNH
  rw [le_div_iff₀ (by positivity)]
  have h1 : NH * (C * Lr) ≤ C * (N * Ln) := by
    have := mul_le_mul hNH hLn hL0.le hN0
    nlinarith
  have h2 : C * (N * Ln) ≤ δ ^ 2 * DU / 19 := by
    have := mul_le_mul_of_nonneg_left hlow hC.le
    have e : C * (1 / (19 * C) * δ ^ 2 * DU) = δ ^ 2 * DU / 19 := by
      field_simp
    linarith
  have hδ2 : 0 ≤ δ ^ 2 := sq_nonneg δ
  have := mul_le_mul_of_nonneg_left hΔ hδ2
  nlinarith

lemma main_core (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (RC RU RV A B : Finset V) (k : ℕ) (DU DC δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hk : 2 ≤ k) (hAk : A.card = k) (hBk : B.card = k)
    (hAB : Disjoint A B) (hABR : Disjoint (A ∪ B) (RC ∪ RU ∪ RV)) (hRCR : Disjoint RC (RU ∪ RV))
    (hGP : GoodPair G RU RV DU δ) (hDU : 0 < DU) (hRU2 : 2 ≤ RU.card) (hDC : 134 ≤ DC)
    (hRCdeg : ∀ x ∈ RC, 3 / 4 * DC ≤ (nbrCount G x RC : ℝ) ∧ (nbrCount G x RC : ℝ) ≤ 5 / 4 * DC)
    (hkRC : (k : ℝ) ≤ RC.card / (100 * Real.log RC.card))
    (hn : 4 * RU.card ≤ Fintype.card V)
    (hlow : ∀ v ∈ RU ∪ RV, (nbrCount G v (A ∪ B ∪ RC) : ℝ) * Real.log (Fintype.card V) ≤
      1 / (19 * Classical.choose lemma_3_1) * δ ^ 2 * DU) :
    ∃ W : Finset V, W ⊆ A ∪ B ∪ RC ∪ RU ∪ RV ∧ IsHamiltonRouter G.Adj W A B := by
  obtain ⟨hC0, -⟩ := Classical.choose_spec lemma_3_1
  obtain ⟨H, hHG, hcd, hΔup, hΔlo, hdegT, hRc⟩ := H_facts G RU RV DU δ hGP hRU2
  obtain ⟨Cyc, Pv, α1, α2, β1, β2, hCRC, hCC, hterm, hdist, hPv, hinj1, hinj2, hcomp⟩ :=
    cycles_data G RC k DC hk hDC hRCdeg hkRC
  obtain ⟨xA, hxA⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨aa, haa1, haa2, haa3⟩ := enum_finset A xA
  obtain ⟨bb, hbb1, hbb2, hbb3⟩ := enum_finset B xA
  rw [hAk] at haa1 haa2 haa3
  rw [hBk] at hbb1 hbb2 hbb3
  obtain ⟨af, haf⟩ : ∃ af : ℕ → V, ∀ i, af i = if i < k - 1 then α2 i else α1 (k - 2) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨bf, hbf⟩ : ∃ bf : ℕ → V, ∀ i, bf i = if i = 0 then β1 0 else β2 (i - 1) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨hafm, hbfm, hafinj, hbfinj⟩ :=
    afbf_facts k hk Cyc α1 α2 β1 β2 af bf hCC hterm hdist haf hbf
  have hCuniq : ∀ j < k - 1, ∀ j' < k - 1, ∀ x, x ∈ Cyc j → x ∈ Cyc j' → j = j' := by
    intro j hj j' hj' x hx hx'
    by_contra hne
    exact Finset.disjoint_left.mp (hCC j hj j' hj' hne) hx hx'
  obtain ⟨G1, hG1⟩ : ∃ G1 : Finset (ℕ × V × V),
      G1 = (Finset.range (k - 1)).biUnion (fun j => (Pv j).image (fun e => (j, e))) := ⟨_, rfl⟩
  obtain ⟨G2, hG2⟩ : ∃ G2 : Finset (ℕ × V × V),
      G2 = (Finset.Ico 1 (k - 1)).image (fun j => (j, β1 j, α1 (j - 1))) := ⟨_, rfl⟩
  obtain ⟨G3, hG3⟩ : ∃ G3 : Finset (ℕ × V × V),
      G3 = (Finset.range k).image (fun i => (k - 1 + i, aa i, af i)) := ⟨_, rfl⟩
  obtain ⟨G4, hG4⟩ : ∃ G4 : Finset (ℕ × V × V),
      G4 = (Finset.range k).image (fun i => (2 * k - 1 + i, bf i, bb i)) := ⟨_, rfl⟩
  have mem1 : ∀ y ∈ G1, ∃ j < k - 1, ∃ e ∈ Pv j, y = (j, e) := by
    intro y hy; rw [hG1, Finset.mem_biUnion] at hy
    obtain ⟨j, hj, hy⟩ := hy; rw [Finset.mem_image] at hy
    obtain ⟨e, he, rfl⟩ := hy
    exact ⟨j, Finset.mem_range.mp hj, e, he, rfl⟩
  have mem2 : ∀ y ∈ G2, ∃ j, 1 ≤ j ∧ j < k - 1 ∧ y = (j, β1 j, α1 (j - 1)) := by
    intro y hy; rw [hG2, Finset.mem_image] at hy
    obtain ⟨j, hj, rfl⟩ := hy; rw [Finset.mem_Ico] at hj
    exact ⟨j, hj.1, hj.2, rfl⟩
  have mem3 : ∀ y ∈ G3, ∃ i < k, y = (k - 1 + i, aa i, af i) := by
    intro y hy; rw [hG3, Finset.mem_image] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    exact ⟨i, Finset.mem_range.mp hi, rfl⟩
  have mem4 : ∀ y ∈ G4, ∃ i < k, y = (2 * k - 1 + i, bf i, bb i) := by
    intro y hy; rw [hG4, Finset.mem_image] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    exact ⟨i, Finset.mem_range.mp hi, rfl⟩
  have memIdx : ∀ y ∈ G1 ∪ G2 ∪ G3 ∪ G4, y ∈ G1 ∨ y ∈ G2 ∨ y ∈ G3 ∨ y ∈ G4 := by
    intro y hy; simp only [Finset.mem_union] at hy; tauto
  have hC' : ∀ x, ∀ j < k - 1, x ∈ Cyc j → x ∈ A ∪ B ∪ RC := fun x j hj hx => by
    simp [hCRC j hj hx]
  have hendp : ∀ y ∈ G1 ∪ G2 ∪ G3 ∪ G4, y.2.1 ∈ A ∪ B ∪ RC ∧ y.2.2 ∈ A ∪ B ∪ RC := by
    intro y hy
    rcases memIdx y hy with h | h | h | h
    · obtain ⟨j, hj, e, he, rfl⟩ := mem1 y h
      exact ⟨hC' _ j hj (hPv j hj e he).1, hC' _ j hj (hPv j hj e he).2.1⟩
    · obtain ⟨j, hj1, hj2, rfl⟩ := mem2 y h
      exact ⟨hC' _ j hj2 (hterm j hj2).2.2.1, hC' _ (j - 1) (by omega) (hterm (j - 1) (by omega)).1⟩
    · obtain ⟨i, hi, rfl⟩ := mem3 y h
      obtain ⟨j, hj, hm⟩ := hafm i hi
      exact ⟨by simp [haa1 i hi], hC' _ j hj hm⟩
    · obtain ⟨i, hi, rfl⟩ := mem4 y h
      obtain ⟨j, hj, hm⟩ := hbfm i hi
      exact ⟨hC' _ j hj hm, by simp [hbb1 i hi]⟩
  have hnotR : ∀ x ∈ A ∪ B ∪ RC, x ∉ RU ∪ RV := by
    intro x hx hxR
    rcases Finset.mem_union.mp hx with hx | hx
    · refine Finset.disjoint_left.mp hABR hx ?_
      simp only [Finset.mem_union] at hxR ⊢; tauto
    · exact Finset.disjoint_left.mp hRCR hx hxR
  have hRU0 : (0 : ℝ) < RU.card := by exact_mod_cast (by omega : 0 < RU.card)
  have hRcard : ((RU ∪ RV).card : ℝ) = 2 * RU.card := by rw [hRc]; push_cast; ring
  have hΔpos : 0 < inducedMaxDegree H (RU ∪ RV) := by
    have : (0 : ℝ) < inducedMaxDegree H (RU ∪ RV) := by nlinarith
    exact_mod_cast this
  obtain ⟨Q, hQ1, hQ2, hQ3⟩ := paths_wrap H (RU ∪ RV) (δ * DU / (5 * (RU.card : ℝ))) (δ / 3)
    (1 / 2) (G1 ∪ G2 ∪ G3 ∪ G4) (by rw [hRc]; omega) hcd hΔpos (by positivity) (by linarith)
    (by rw [hRcard]; exact real_gamma δ DU _ _ hδ0 hδ1 hDU hRU0 hΔup) (fun y hy => ⟨hnotR _ (hendp y hy).1, hnotR _ (hendp y hy).2⟩) (by norm_num)
    (by norm_num) (idx_mult k Cyc Pv α1 α2 β1 β2 aa bb af bf G1 G2 G3 G4 mem1 mem2 mem3 mem4 hCuniq hPv hinj1 hinj2
      hterm haa2 hbb2 hafinj hbfinj)
    (by
        intro y hy
        have h1 := hdegT _ (hnotR _ (hendp y hy).1)
        have h2 := hdegT _ (hnotR _ (hendp y hy).2)
        constructor <;> nlinarith)
    (by
        intro v hv
        have hsub : (G1 ∪ G2 ∪ G3 ∪ G4).image (fun i => i.2.1) ∪
            (G1 ∪ G2 ∪ G3 ∪ G4).image (fun i => i.2.2) ⊆ A ∪ B ∪ RC := by
          intro x hx
          rcases Finset.mem_union.mp hx with hx | hx <;> rw [Finset.mem_image] at hx <;>
            obtain ⟨y, hy, rfl⟩ := hx
          · exact (hendp y hy).1
          · exact (hendp y hy).2
        have hN := (nbr_le_of H G v _ _ (fun x hx h => ⟨hx, hHG _ _ h⟩)).trans (nbr_mono G v hsub)
        have hNr : (nbrCount H v ((G1 ∪ G2 ∪ G3 ∪ G4).image (fun i => i.2.1) ∪
            (G1 ∪ G2 ∪ G3 ∪ G4).image (fun i => i.2.2)) : ℝ) ≤ nbrCount G v (A ∪ B ∪ RC) := by
          exact_mod_cast hN
        have h8 : (8 : ℝ) ≤ 2 * ((RU ∪ RV).card : ℝ) := by
          rw [hRcard]; have : (2 : ℝ) ≤ RU.card := by exact_mod_cast hRU2
          linarith
        have hL0 : 0 < Real.log (2 * ((RU ∪ RV).card : ℝ)) := Real.log_pos (by linarith)
        have hLn : Real.log (2 * ((RU ∪ RV).card : ℝ)) ≤ Real.log (Fintype.card V) := by
          apply Real.log_le_log (by linarith)
          rw [hRcard]
          have : ((4 * RU.card : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
          push_cast at this
          linarith
        have hΔ18 : 18 * DU ≤ 19 * (inducedMaxDegree H (RU ∪ RV) : ℝ) := by nlinarith
        exact real_degR _ δ DU _ _ _ _ _ hC0 hδ0 hNr (Nat.cast_nonneg _) hL0 hLn (hlow v hv) hΔ18)
  have hCR : ∀ j < k - 1, Disjoint (Cyc j) (RU ∪ RV) := fun j hj =>
    Finset.disjoint_left.mpr (fun x hx => hnotR x (hC' x j hj hx))
  have hAC : ∀ x ∈ A, ∀ j < k - 1, x ∉ Cyc j := by
    intro x hx j hj hxC
    refine Finset.disjoint_left.mp hABR (Finset.mem_union_left _ hx) ?_
    simp [hCRC j hj hxC]
  have hBC : ∀ x ∈ B, ∀ j < k - 1, x ∉ Cyc j := by
    intro x hx j hj hxC
    refine Finset.disjoint_left.mp hABR (Finset.mem_union_right _ hx) ?_
    simp [hCRC j hj hxC]
  obtain ⟨W, hWsub, hWR⟩ := assemble G.Adj k hk (RU ∪ RV) Cyc Pv α1 α2 β1 β2 aa bb af bf
    (G1 ∪ G2 ∪ G3 ∪ G4) Q hCR hCC
    (fun i hi => hnotR _ (by simp [haa1 i hi])) (fun i hi => hnotR _ (by simp [hbb1 i hi]))
    (fun i hi => hAC _ (haa1 i hi)) (fun i hi => hBC _ (hbb1 i hi))
    (fun i hi i' hi' h => Finset.disjoint_left.mp hAB (haa1 i hi) (h ▸ hbb1 i' hi'))
    haa2 hbb2 hterm hdist hPv hcomp haf hbf
    (fun j hj e he => by
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_union]
      left; left; left
      rw [hG1, Finset.mem_biUnion]
      exact ⟨j, Finset.mem_range.mpr hj, Finset.mem_image_of_mem _ he⟩)
    (fun j hj1 hj2 => by
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_union]
      left; left; right
      rw [hG2, Finset.mem_image]
      exact ⟨j, Finset.mem_Ico.mpr ⟨hj1, hj2⟩, rfl⟩)
    (fun i hi => by
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_union]
      left; right
      rw [hG3, Finset.mem_image]
      exact ⟨i, Finset.mem_range.mpr hi, rfl⟩)
    (fun i hi => by
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_union]
      right
      rw [hG4, Finset.mem_image]
      exact ⟨i, Finset.mem_range.mpr hi, rfl⟩)
    (fun y hy => rpath_mono hHG (hQ1 y hy)) hQ2 hQ3
  have hAeq : (Finset.range k).image aa = A := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact haa1 i hi
    · intro hx; exact haa3 x hx
  have hBeq : (Finset.range k).image bb = B := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hbb1 i hi
    · intro hx; exact hbb3 x hx
  rw [hAeq, hBeq] at hWR
  refine ⟨W, ?_, hWR⟩
  intro x hx
  rcases hWsub x hx with ⟨j, hj, h⟩ | h | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · have := hCRC j hj h
    simp only [Finset.mem_union]; tauto
  · simp only [Finset.mem_union] at h ⊢; tauto
  · have := haa1 i hi
    simp only [Finset.mem_union]; tauto
  · have := hbb1 i hi
    simp only [Finset.mem_union]; tauto

end MHx_RL

open Classical in
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (RC RU RV A B : Finset V) (k : ℕ) (DU DC δ : ℝ),
      0 < δ → δ ≤ 1 / 2 → 2 ≤ k → A.card = k → B.card = k →
      Disjoint A B → Disjoint (A ∪ B) (RC ∪ RU ∪ RV) → Disjoint RC (RU ∪ RV) →
      GoodPair G RU RV DU δ → 0 < DU → 2 ≤ RU.card →
      134 ≤ DC → (∀ x ∈ RC, 3 / 4 * DC ≤ (nbrCount G x RC : ℝ) ∧ (nbrCount G x RC : ℝ) ≤ 5 / 4 * DC) →
      (k : ℝ) ≤ RC.card / (100 * Real.log RC.card) →
      4 * RU.card ≤ Fintype.card V →
      (∀ v ∈ RU ∪ RV, (nbrCount G v (A ∪ B ∪ RC) : ℝ) * Real.log (Fintype.card V) ≤ c * δ ^ 2 * DU) →
      ∃ W : Finset V, W ⊆ A ∪ B ∪ RC ∪ RU ∪ RV ∧ IsHamiltonRouter G.Adj W A B := by
  obtain ⟨hC0, -⟩ := Classical.choose_spec lemma_3_1
  refine ⟨1 / (19 * Classical.choose lemma_3_1), by positivity, ?_⟩
  intro V _ _ G _ RC RU RV A B k DU DC δ hδ0 hδ1 hk hAk hBk hAB hABR hRCR hGP hDU hRU2 hDC hRCdeg
    hkRC hn hlow
  exact MHx_RL.main_core V G RC RU RV A B k DU DC δ hδ0 hδ1 hk hAk hBk hAB hABR hRCR hGP hDU hRU2
    hDC hRCdeg hkRC hn hlow
