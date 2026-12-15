-- Prove2me | solution 1 for SNPTreedepth.lemma_25
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:50:37.843762+00:00
-- url     : https://prove2.me/submissions/c266308a-6848-430c-98d4-d4e7f1081398

import Mathlib
import Definitions.hex_31.hex_ce.Def_SNPTreedepth_Structure
import Definitions.hex_01.hex_30.Def_SNPTreedepth_treedepth
import Definitions.hex_23.hex_cc.Def_SNPTreedepth_ptype

set_option autoImplicit false

open SNPTreedepth

namespace L25

section Tree
variable {V : Type*}

theorem depth_pos (T : RootedForest V) (v : V) : 1 ≤ T.depth v := by
  cases hpar : T.parent v with
  | none => rw [T.depth_root v hpar]
  | some w => rw [T.depth_parent v w hpar]; omega

theorem forest_ind (T : RootedForest V) (P : V → Prop)
    (hr : ∀ v, T.parent v = none → P v)
    (hs : ∀ v w, T.parent v = some w → P w → P v) : ∀ v, P v := by
  have : ∀ n v, T.depth v = n → P v := by
    intro n
    induction n with
    | zero => intro v hv; have := depth_pos T v; omega
    | succ n ih =>
      intro v hv
      cases hpar : T.parent v with
      | none => exact hr v hpar
      | some w => exact hs v w hpar (ih w (by have := T.depth_parent v w hpar; omega))
  exact fun v => this _ v rfl

theorem rootPath_root (T : RootedForest V) (v : V) (h : T.parent v = none) :
    T.rootPath v = [v] := by
  unfold RootedForest.rootPath
  rw [T.depth_root v h]
  rfl

theorem rootPath_child (T : RootedForest V) (v w : V) (h : T.parent v = some w) :
    T.rootPath v = T.rootPath w ++ [v] := by
  unfold RootedForest.rootPath
  rw [T.depth_parent v w h]
  obtain ⟨k, hk⟩ : ∃ k, T.depth w = k + 1 := ⟨T.depth w - 1, by have := depth_pos T w; omega⟩
  rw [hk]
  simp [RootedForest.rootPathAux, h]

theorem rootPath_length (T : RootedForest V) (v : V) :
    (T.rootPath v).length = T.depth v := by
  refine forest_ind T (fun v => (T.rootPath v).length = T.depth v) ?_ ?_ v
  · intro v h; rw [rootPath_root T v h, T.depth_root v h]; rfl
  · intro v w h ih
    rw [rootPath_child T v w h, T.depth_parent v w h, List.length_append, ih]; rfl

theorem height_le_card [Fintype V] (T : RootedForest V) : T.height ≤ Fintype.card V := by
  classical
  have hex : ∀ v, ∀ d, 1 ≤ d → d ≤ T.depth v → ∃ u, T.depth u = d := by
    refine forest_ind T _ ?_ ?_
    · intro v h d h1 h2
      rw [T.depth_root v h] at h2
      exact ⟨v, by rw [T.depth_root v h]; omega⟩
    · intro v w h ih d h1 h2
      rw [T.depth_parent v w h] at h2
      by_cases hd : d = T.depth w + 1
      · exact ⟨v, by rw [T.depth_parent v w h, hd]⟩
      · exact ih d h1 (by omega)
  have hsub : Finset.Icc 1 T.height ⊆ Finset.univ.image T.depth := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    rcases isEmpty_or_nonempty V with hV | hV
    · have : T.height = 0 := by
        unfold RootedForest.height
        rw [Finset.univ_eq_empty]; rfl
      omega
    · obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset V)
        Finset.univ_nonempty T.depth
      have hv' : T.height = T.depth v := hv
      obtain ⟨u, hu⟩ := hex v d hd.1 (by omega)
      exact Finset.mem_image.2 ⟨u, Finset.mem_univ _, hu⟩
  have := Finset.card_le_card hsub
  rw [Nat.card_Icc] at this
  exact (by omega : T.height ≤ _).trans (this.trans (Finset.card_image_le.trans (by simp)))

theorem depth_le_height [Fintype V] (T : RootedForest V) (v : V) : T.depth v ≤ T.height :=
  Finset.le_sup (f := T.depth) (Finset.mem_univ v)

theorem mem_children [Fintype V] (T : RootedForest V) (v c : V) :
    c ∈ T.children v ↔ T.parent c = some v := by
  unfold RootedForest.children
  simp

end Tree

section PT
variable {σ : Signature} {V : Type*} [Fintype V]

theorem ptypeAux_leaf (R : Structure σ V) (T : RootedForest V) (p : ℕ) (v : V)
    (hc : T.children v = ∅) (n : ℕ) :
    ptypeAux R T p n v = Encodable.encode (atp R (T.rootPath v), (∅ : Finset (ℕ × ℕ))) := by
  cases n with
  | zero => rfl
  | succ n => simp [ptypeAux, hc]

theorem ptypeAux_succ_congr (R : Structure σ V) (T : RootedForest V) (p : ℕ) (v : V) (n m : ℕ)
    (h : ∀ c ∈ T.children v, ptypeAux R T p n c = ptypeAux R T p m c) :
    ptypeAux R T p (n + 1) v = ptypeAux R T p (m + 1) v := by
  classical
  simp only [ptypeAux]
  congr 2
  apply Finset.image_congr
  intro c hc
  simp only
  rw [h c hc]
  congr 3
  apply Finset.filter_congr
  intro c' hc'
  rw [h c' hc']

theorem stab (R : Structure σ V) (T : RootedForest V) (p : ℕ) :
    ∀ (k : ℕ) (v : V) (n m : ℕ), T.height ≤ T.depth v + k → k ≤ n → k ≤ m →
      ptypeAux R T p n v = ptypeAux R T p m v := by
  intro k
  induction k with
  | zero =>
    intro v n m hv _ _
    have hc : T.children v = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro c hc
      rw [mem_children] at hc
      have := T.depth_parent c v hc
      have := depth_le_height T c
      omega
    rw [ptypeAux_leaf R T p v hc, ptypeAux_leaf R T p v hc]
  | succ k ih =>
    intro v n m hv hn hm
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    apply ptypeAux_succ_congr
    intro c hc
    rw [mem_children] at hc
    have := T.depth_parent c v hc
    exact ih c n m (by omega) (by omega) (by omega)

open Classical in
theorem ptype_eq (R : Structure σ V) (T : RootedForest V) (p : ℕ) (v : V) :
    ptype R T p v = Encodable.encode (atp R (T.rootPath v),
      (T.children v).image (fun c => (ptype R T p c, min p (typeCount R T p v (ptype R T p c))))) := by
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  have hh := height_le_card T
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card V = N + 1 := ⟨Fintype.card V - 1, by omega⟩
  have hch : ∀ c ∈ T.children v, ptypeAux R T p N c = ptype R T p c := by
    intro c hc
    rw [mem_children] at hc
    have := T.depth_parent c v hc
    have := depth_pos T v
    unfold ptype
    exact stab R T p N c N _ (by omega) le_rfl (by omega)
  have hv : ptype R T p v = ptypeAux R T p (N + 1) v := by unfold ptype; rw [hN]
  rw [hv]
  simp only [ptypeAux]
  congr 2
  apply Finset.image_congr
  intro c hc
  simp only
  rw [hch c hc]
  congr 2
  unfold typeCount
  congr 1
  apply Finset.filter_congr
  intro c' hc'
  rw [hch c' hc']

theorem abund_iff (R : Structure σ V) (T : RootedForest V) (p : ℕ) (w : V) (t : ℕ) :
    AbundantIn p t (ptype R T p w) ↔
      (∃ c, T.parent c = some w ∧ ptype R T p c = t) ∧ p ≤ typeCount R T p w t := by
  classical
  unfold AbundantIn
  rw [ptype_eq R T p w]
  simp only [Encodable.encodek, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨lam, δ, ⟨-, rfl⟩, hmem⟩
    rw [Finset.mem_image] at hmem
    obtain ⟨c, hc, heq⟩ := hmem
    rw [mem_children] at hc
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    refine ⟨⟨c, hc, h1⟩, ?_⟩
    rw [h1] at h2
    exact min_eq_left_iff.1 h2
  · rintro ⟨⟨c, hc, h1⟩, h2⟩
    refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
    rw [Finset.mem_image]
    refine ⟨c, (mem_children T w c).2 hc, ?_⟩
    rw [h1, min_eq_left h2]

theorem typeCount_pos_iff (R : Structure σ V) (T : RootedForest V) (p : ℕ) (w : V) (t : ℕ) :
    0 < typeCount R T p w t ↔ ∃ c, T.parent c = some w ∧ ptype R T p c = t := by
  classical
  unfold typeCount
  rw [Finset.card_pos]
  constructor
  · rintro ⟨c, hc⟩
    rw [Finset.mem_filter, mem_children] at hc
    exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [Finset.mem_filter, mem_children]; exact hc⟩

theorem count_min_eq (R : Structure σ V) (T : RootedForest V) (p : ℕ) (w w' : V)
    (h : ptype R T p w = ptype R T p w') (t : ℕ) :
    min p (typeCount R T p w t) = min p (typeCount R T p w' t) := by
  classical
  have key : ∀ a b : V, ptype R T p a = ptype R T p b → 0 < typeCount R T p a t →
      0 < typeCount R T p b t ∧ min p (typeCount R T p a t) = min p (typeCount R T p b t) := by
    intro a b hab hpos
    rw [typeCount_pos_iff] at hpos
    obtain ⟨c, hc, hct⟩ := hpos
    rw [ptype_eq R T p a, ptype_eq R T p b] at hab
    have hab' := Encodable.encode_injective hab
    simp only [Prod.mk.injEq] at hab'
    have hmem : (t, min p (typeCount R T p a t)) ∈
        (T.children a).image (fun c => (ptype R T p c, min p (typeCount R T p a (ptype R T p c)))) := by
      rw [Finset.mem_image]
      exact ⟨c, (mem_children T a c).2 hc, by rw [hct]⟩
    rw [hab'.2, Finset.mem_image] at hmem
    obtain ⟨c', hc', heq⟩ := hmem
    simp only [Prod.mk.injEq] at heq
    rw [mem_children] at hc'
    refine ⟨(typeCount_pos_iff R T p b t).2 ⟨c', hc', heq.1⟩, ?_⟩
    rw [← heq.2, heq.1]
  by_cases h1 : 0 < typeCount R T p w t
  · exact (key w w' h h1).2
  · by_cases h2 : 0 < typeCount R T p w' t
    · exact ((key w' w h.symm h2).2).symm
    · have e1 : typeCount R T p w t = 0 := by omega
      have e2 : typeCount R T p w' t = 0 := by omega
      rw [e1, e2]

end PT

section Rank
variable {α : Type*} [LinearOrder α]

theorem rank_exists (F : Finset α) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ F.card) :
    ∃ c ∈ F, (F.filter (· ≤ c)).card = i := by
  classical
  let e := F.orderEmbOfFin rfl
  let i0 : Fin F.card := ⟨i - 1, by omega⟩
  refine ⟨e i0, F.orderEmbOfFin_mem rfl i0, ?_⟩
  have : F.filter (· ≤ e i0) = (Finset.Iic i0).map e.toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iic, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hx, hle⟩
      have : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨j, rfl⟩ := this
      exact ⟨j, e.le_iff_le.1 hle, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨F.orderEmbOfFin_mem rfl j, e.le_iff_le.2 hj⟩
  rw [this, Finset.card_map, Fin.card_Iic]
  show i - 1 + 1 = i
  omega

theorem rank_mono (F : Finset α) {c c' : α} (h : c ≤ c') :
    (F.filter (· ≤ c)).card ≤ (F.filter (· ≤ c')).card := by
  apply Finset.card_le_card
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, hx.2.trans h⟩

theorem rank_lt (F : Finset α) {c c' : α} (hc' : c' ∈ F) (h : c < c') :
    (F.filter (· ≤ c)).card < (F.filter (· ≤ c')).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨c', by rw [Finset.mem_filter]; exact ⟨hc', le_rfl⟩,
      by rw [Finset.mem_filter]; intro hx; exact absurd hx.2 (not_le.2 h)⟩
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans h.le⟩

theorem rank_inj (F : Finset α) {c c' : α} (hc : c ∈ F) (hc' : c' ∈ F)
    (h : (F.filter (· ≤ c)).card = (F.filter (· ≤ c')).card) : c = c' := by
  rcases lt_trichotomy c c' with h1 | h1 | h1
  · have := rank_lt F hc' h1; omega
  · exact h1
  · have := rank_lt F hc h1; omega

theorem rank_le_iff (F : Finset α) {c c' : α} (hc : c ∈ F) :
    (F.filter (· ≤ c)).card ≤ (F.filter (· ≤ c')).card ↔ c ≤ c' := by
  constructor
  · intro h
    by_contra hn
    have := rank_lt F hc (not_le.1 hn)
    omega
  · exact rank_mono F

theorem rank_pos (F : Finset α) {c : α} (hc : c ∈ F) : 1 ≤ (F.filter (· ≤ c)).card :=
  Finset.card_pos.2 ⟨c, by rw [Finset.mem_filter]; exact ⟨hc, le_rfl⟩⟩

theorem rank_le_card (F : Finset α) (c : α) : (F.filter (· ≤ c)).card ≤ F.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

end Rank

theorem rank_idem (I : Finset ℕ) (i : ℕ) (hi : i ∈ I) :
    (((I.image (fun i => (I.filter (· ≤ i)).card))).filter
      (· ≤ (I.filter (· ≤ i)).card)).card = (I.filter (· ≤ i)).card := by
  classical
  have : (I.image (fun i => (I.filter (· ≤ i)).card)).filter (· ≤ (I.filter (· ≤ i)).card)
      = (I.filter (· ≤ i)).image (fun i => (I.filter (· ≤ i)).card) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨i', hi', rfl⟩, hle⟩
      exact ⟨i', ⟨hi', (rank_le_iff I hi').1 hle⟩, rfl⟩
    · rintro ⟨i', ⟨hi', hle⟩, rfl⟩
      exact ⟨⟨i', hi', rfl⟩, rank_mono I hle⟩
  rw [this, Finset.card_image_of_injOn]
  intro a ha b hb hab
  rw [Finset.coe_filter] at ha hb
  exact rank_inj I ha.1 hb.1 hab

section Route
variable {σ : Signature} {V : Type*} [Fintype V] [LinearOrder V]

open Classical in
noncomputable def Fch (R : Structure σ V) (T : RootedForest V) (p : ℕ) (w : V) (t : ℕ) : Finset V :=
  (T.children w).filter (fun c => ptype R T p c = t)

theorem mem_Fch (R : Structure σ V) (T : RootedForest V) (p : ℕ) (w : V) (t : ℕ) (c : V) :
    c ∈ Fch R T p w t ↔ T.parent c = some w ∧ ptype R T p c = t := by
  unfold Fch
  rw [Finset.mem_filter, mem_children]

theorem typeCount_eq (R : Structure σ V) (T : RootedForest V) (p : ℕ) (w : V) (t : ℕ) :
    typeCount R T p w t = (Fch R T p w t).card := by
  unfold typeCount Fch
  congr

theorem routeIndex_eq (R : Structure σ V) (T : RootedForest V) (p : ℕ) (v w : V)
    (h : T.parent v = some w) :
    routeIndex R T p v = ((Fch R T p w (ptype R T p v)).filter (· ≤ v)).card := by
  unfold routeIndex
  rw [h]
  simp only
  congr 1
  ext c
  simp only [Finset.mem_filter, mem_Fch, mem_children, and_assoc]

theorem child_exists (R : Structure σ V) (T : RootedForest V) (p : ℕ) (w : V) (t i : ℕ)
    (h1 : 1 ≤ i) (h2 : i ≤ typeCount R T p w t) :
    ∃ c, T.parent c = some w ∧ ptype R T p c = t ∧ routeIndex R T p c = i := by
  rw [typeCount_eq] at h2
  obtain ⟨c, hc, hi⟩ := rank_exists (Fch R T p w t) i h1 h2
  rw [mem_Fch] at hc
  refine ⟨c, hc.1, hc.2, ?_⟩
  rw [routeIndex_eq R T p c w hc.1, hc.2]
  exact hi

theorem child_inj (R : Structure σ V) (T : RootedForest V) (p : ℕ) (w c c' : V)
    (hc : T.parent c = some w) (hc' : T.parent c' = some w)
    (ht : ptype R T p c = ptype R T p c') (hi : routeIndex R T p c = routeIndex R T p c') :
    c = c' := by
  rw [routeIndex_eq R T p c w hc, routeIndex_eq R T p c' w hc', ht] at hi
  exact rank_inj _ ((mem_Fch R T p w _ c).2 ⟨hc, ht⟩) ((mem_Fch R T p w _ c').2 ⟨hc', rfl⟩) hi

theorem ri_bounds (R : Structure σ V) (T : RootedForest V) (p : ℕ) (w c : V)
    (hc : T.parent c = some w) :
    1 ≤ routeIndex R T p c ∧ routeIndex R T p c ≤ typeCount R T p w (ptype R T p c) := by
  rw [routeIndex_eq R T p c w hc, typeCount_eq]
  exact ⟨rank_pos _ ((mem_Fch R T p w _ c).2 ⟨hc, rfl⟩), rank_le_card _ _⟩

theorem route_root (R : Structure σ V) (T : RootedForest V) (p : ℕ) (v : V)
    (h : T.parent v = none) : route R T p v = [(ptype R T p v, 1)] := by
  unfold route
  rw [rootPath_root T v h]
  simp [routeIndex, h]

theorem route_child (R : Structure σ V) (T : RootedForest V) (p : ℕ) (v w : V)
    (h : T.parent v = some w) :
    route R T p v = route R T p w ++ [(ptype R T p v, routeIndex R T p v)] := by
  unfold route
  rw [rootPath_child T v w h]
  simp

theorem route_length (R : Structure σ V) (T : RootedForest V) (p : ℕ) (v : V) :
    (route R T p v).length = T.depth v := by
  unfold route
  rw [List.length_map, rootPath_length]

theorem route_snoc (R : Structure σ V) (T : RootedForest V) (p : ℕ) (v : V) :
    ∃ l, route R T p v = l ++ [(ptype R T p v, routeIndex R T p v)] := by
  cases h : T.parent v with
  | none => exact ⟨[], by rw [route_root R T p v h]; simp [routeIndex, h]⟩
  | some w => exact ⟨_, route_child R T p v w h⟩

theorem route_inj (R : Structure σ V) (T : RootedForest V) (p : ℕ) (hT : T.IsTree) :
    ∀ u u', route R T p u = route R T p u' → u = u' := by
  refine forest_ind T _ ?_ ?_
  · intro u hu u' h
    cases hu' : T.parent u' with
    | none => exact hT.unique hu hu'
    | some w' =>
      have := congrArg List.length h
      rw [route_length, route_length, T.depth_root u hu, T.depth_parent u' w' hu'] at this
      have := depth_pos T w'
      omega
  · intro u w hu ih u' h
    cases hu' : T.parent u' with
    | none =>
      have := congrArg List.length h
      rw [route_length, route_length, T.depth_root u' hu', T.depth_parent u w hu] at this
      have := depth_pos T w
      omega
    | some w' =>
      rw [route_child R T p u w hu, route_child R T p u' w' hu'] at h
      have hlen : (route R T p w).length = (route R T p w').length := by
        have := congrArg List.length h
        simpa using this
      obtain ⟨h1, h2⟩ := List.append_inj h hlen
      have hw := ih w' h1
      subst hw
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h2
      exact child_inj R T p w u u' hu hu' h2.1 h2.2

end Route
section Norm

open Classical in
theorem norm_getElem? (p : ℕ) (S : Finset (List (ℕ × ℕ))) (ϱ : List (ℕ × ℕ)) (ℓ : ℕ) :
    (normalize p S ϱ)[ℓ]? = (ϱ[ℓ]?).map (fun e =>
      if EntryAbundant p ϱ ℓ then (e.1, ((abundantIndices p S).filter (· ≤ e.2)).card) else e) := by
  unfold SNPTreedepth.normalize
  rw [List.getElem?_mapIdx]

theorem norm_length (p : ℕ) (S : Finset (List (ℕ × ℕ))) (ϱ : List (ℕ × ℕ)) :
    (normalize p S ϱ).length = ϱ.length := by
  unfold SNPTreedepth.normalize
  rw [List.length_mapIdx]

theorem EA_of (p : ℕ) (ϱ ϱ' : List (ℕ × ℕ)) (ℓ : ℕ)
    (h : ∀ ℓ : ℕ, (ϱ'[ℓ]?).map Prod.fst = (ϱ[ℓ]?).map Prod.fst) :
    EntryAbundant p ϱ' ℓ → EntryAbundant p ϱ ℓ := by
  rintro ⟨e, e', h1, h2, h3, h4⟩
  have a1 := h ℓ
  have a2 := h (ℓ - 1)
  rw [h2] at a1
  rw [h3] at a2
  obtain ⟨x, hx, hx'⟩ := Option.map_eq_some_iff.1 a1.symm
  obtain ⟨y, hy, hy'⟩ := Option.map_eq_some_iff.1 a2.symm
  refine ⟨x, y, h1, hx, hy, ?_⟩
  rw [hx', hy']
  exact h4

theorem EA_congr (p : ℕ) (ϱ ϱ' : List (ℕ × ℕ)) (ℓ : ℕ)
    (h : ∀ ℓ : ℕ, (ϱ'[ℓ]?).map Prod.fst = (ϱ[ℓ]?).map Prod.fst) :
    EntryAbundant p ϱ' ℓ ↔ EntryAbundant p ϱ ℓ :=
  ⟨EA_of p ϱ ϱ' ℓ h, EA_of p ϱ' ϱ ℓ (fun ℓ => (h ℓ).symm)⟩

theorem EA_prefix (p : ℕ) (ϱ t : List (ℕ × ℕ)) (ℓ : ℕ) (hℓ : ℓ < ϱ.length) :
    EntryAbundant p (ϱ ++ t) ℓ ↔ EntryAbundant p ϱ ℓ := by
  unfold EntryAbundant
  rw [List.getElem?_append_left hℓ, List.getElem?_append_left (by omega : ℓ - 1 < ϱ.length)]

theorem EA_zero (p : ℕ) (ϱ : List (ℕ × ℕ)) : ¬ EntryAbundant p ϱ 0 := by
  rintro ⟨_, _, h, _⟩
  omega

theorem EA_last (p : ℕ) (l : List (ℕ × ℕ)) (a e : ℕ × ℕ) :
    EntryAbundant p (l ++ [a] ++ [e]) (l ++ [a]).length ↔ AbundantIn p e.1 a.1 := by
  have h1 : (l ++ [a] ++ [e])[(l ++ [a]).length]? = some e := by simp
  have h2 : (l ++ [a] ++ [e])[(l ++ [a]).length - 1]? = some a := by simp
  unfold EntryAbundant
  rw [h1, h2]
  constructor
  · rintro ⟨x, y, -, hx, hy, h⟩
    cases hx; cases hy
    exact h
  · intro h
    exact ⟨e, a, by simp, rfl, rfl, h⟩

theorem norm_fst (p : ℕ) (S : Finset (List (ℕ × ℕ))) (ϱ : List (ℕ × ℕ)) (ℓ : ℕ) :
    ((normalize p S ϱ)[ℓ]?).map Prod.fst = (ϱ[ℓ]?).map Prod.fst := by
  classical
  rw [norm_getElem?]
  cases ϱ[ℓ]? with
  | none => rfl
  | some e =>
    simp only [Option.map_some]
    split_ifs <;> rfl

open Classical in
theorem norm_snoc (p : ℕ) (S : Finset (List (ℕ × ℕ))) (ϱ : List (ℕ × ℕ)) (e : ℕ × ℕ) :
    normalize p S (ϱ ++ [e]) = normalize p S ϱ ++
      [if EntryAbundant p (ϱ ++ [e]) ϱ.length then
        (e.1, ((abundantIndices p S).filter (· ≤ e.2)).card) else e] := by
  apply List.ext_getElem?
  intro ℓ
  rw [norm_getElem?]
  rcases lt_trichotomy ℓ ϱ.length with h | h | h
  · rw [List.getElem?_append_left h,
      List.getElem?_append_left (by rw [norm_length]; exact h), norm_getElem?]
    simp only [EA_prefix p ϱ [e] ℓ h]
  · subst h
    rw [List.getElem?_append_right le_rfl,
      List.getElem?_append_right (by rw [norm_length]), norm_length]
    simp
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp [norm_length]; omega)]
    rfl

theorem norm_last_fst (p : ℕ) (S : Finset (List (ℕ × ℕ))) (l l' : List (ℕ × ℕ)) (a b : ℕ × ℕ)
    (h : normalize p S (l ++ [a]) = l' ++ [b]) : b.1 = a.1 := by
  classical
  rw [norm_snoc] at h
  have := (List.append_inj' h (by simp)).2
  simp only [List.cons.injEq, and_true] at this
  rw [← this]
  split_ifs <;> rfl

theorem mem_abund (p : ℕ) (S : Finset (List (ℕ × ℕ))) (j : ℕ) :
    j ∈ abundantIndices p S ↔
      ∃ ϱ ∈ S, ∃ ℓ e, ϱ[ℓ]? = some e ∧ EntryAbundant p ϱ ℓ ∧ e.2 = j := by
  classical
  unfold abundantIndices
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨ϱ, hϱ, h⟩
    rw [Finset.mem_image] at h
    obtain ⟨ℓ, hℓ, rfl⟩ := h
    rw [Finset.mem_filter, Finset.mem_range] at hℓ
    exact ⟨ϱ, hϱ, ℓ, ϱ[ℓ], List.getElem?_eq_getElem hℓ.1, hℓ.2,
      by rw [List.getElem?_eq_getElem hℓ.1]; rfl⟩
  · rintro ⟨ϱ, hϱ, ℓ, e, he, hab, rfl⟩
    refine ⟨ϱ, hϱ, ?_⟩
    rw [Finset.mem_image]
    refine ⟨ℓ, ?_, by rw [he]; rfl⟩
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨(List.getElem?_eq_some_iff.1 he).1, hab⟩

theorem card_abund (p : ℕ) (S : Finset (List (ℕ × ℕ))) (h : ℕ) (hS : ∀ ϱ ∈ S, ϱ.length ≤ h) :
    (abundantIndices p S).card ≤ S.card * h := by
  classical
  unfold abundantIndices
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_sum (g := fun _ => h) ?_).trans (by simp)
  intro ϱ hϱ
  refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
  rw [Finset.card_range]
  exact hS ϱ hϱ

theorem abund_norm (p : ℕ) (S : Finset (List (ℕ × ℕ))) :
    abundantIndices p (S.image (normalize p S)) =
      (abundantIndices p S).image (fun i => ((abundantIndices p S).filter (· ≤ i)).card) := by
  classical
  ext j
  rw [mem_abund, Finset.mem_image]
  constructor
  · rintro ⟨ϱ', hϱ', ℓ, e', he', hab', rfl⟩
    rw [Finset.mem_image] at hϱ'
    obtain ⟨ϱ, hϱ, rfl⟩ := hϱ'
    have hab : EntryAbundant p ϱ ℓ := (EA_congr p ϱ _ ℓ (norm_fst p S ϱ)).1 hab'
    rw [norm_getElem?] at he'
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 he'
    rw [if_pos hab]
    exact ⟨e.2, (mem_abund p S _).2 ⟨ϱ, hϱ, ℓ, e, he, hab, rfl⟩, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    rw [mem_abund] at hi
    obtain ⟨ϱ, hϱ, ℓ, e, he, hab, rfl⟩ := hi
    refine ⟨normalize p S ϱ, Finset.mem_image_of_mem _ hϱ, ℓ,
      (e.1, ((abundantIndices p S).filter (· ≤ e.2)).card), ?_,
      (EA_congr p ϱ _ ℓ (norm_fst p S ϱ)).2 hab, rfl⟩
    rw [norm_getElem?, he, Option.map_some, if_pos hab]

theorem norm_idem (p : ℕ) (S : Finset (List (ℕ × ℕ))) (ϱ : List (ℕ × ℕ)) (hϱ : ϱ ∈ S) :
    normalize p (S.image (normalize p S)) (normalize p S ϱ) = normalize p S ϱ := by
  classical
  apply List.ext_getElem?
  intro ℓ
  rw [norm_getElem?, abund_norm, norm_getElem?]
  cases he : ϱ[ℓ]? with
  | none => rfl
  | some e =>
    by_cases hab : EntryAbundant p ϱ ℓ
    · have hab' := (EA_congr p ϱ _ ℓ (norm_fst p S ϱ)).2 hab
      simp only [Option.map_some, if_pos hab, if_pos hab']
      rw [rank_idem _ e.2 ((mem_abund p S _).2 ⟨ϱ, hϱ, ℓ, e, he, hab, rfl⟩)]
    · have hab' := fun h => hab ((EA_congr p ϱ _ ℓ (norm_fst p S ϱ)).1 h)
      simp only [Option.map_some, if_neg hab, if_neg hab']

end Norm

section NR
variable {σ : Signature} {V : Type*} [Fintype V] [LinearOrder V]

theorem norm_route_root (R : Structure σ V) (T : RootedForest V) (p : ℕ)
    (S : Finset (List (ℕ × ℕ))) (u : V) (hu : T.parent u = none) :
    normalize p S (route R T p u) = route R T p u := by
  classical
  rw [route_root R T p u hu]
  have := norm_snoc p S [] (ptype R T p u, 1)
  simp only [List.nil_append, List.length_nil, if_neg (EA_zero p _)] at this
  rw [this]
  unfold SNPTreedepth.normalize
  rfl

open Classical in
theorem norm_route_child (R : Structure σ V) (T : RootedForest V) (p : ℕ)
    (S : Finset (List (ℕ × ℕ))) (u w : V) (hu : T.parent u = some w) :
    normalize p S (route R T p u) = normalize p S (route R T p w) ++
      [if AbundantIn p (ptype R T p u) (ptype R T p w) then
        (ptype R T p u, ((abundantIndices p S).filter (· ≤ routeIndex R T p u)).card)
        else (ptype R T p u, routeIndex R T p u)] := by
  rw [route_child R T p u w hu, norm_snoc]
  obtain ⟨l, hl⟩ := route_snoc R T p w
  have := EA_last p l (ptype R T p w, routeIndex R T p w) (ptype R T p u, routeIndex R T p u)
  rw [← hl] at this
  simp only [this]

end NR
end L25

theorem solution {σ : Signature} {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (R : Structure σ V) (T : RootedForest V) (hT : IsTDDecomp R T) (p : ℕ) (hp : 1 ≤ p) {z : ℕ}
    (v : Fin z → V) (hz : z * T.height ≤ p) :
    (∃! w : Fin z → V, IsRealizing R T p (pattern R T p v) w) ∧
    ∀ w : Fin z → V, IsRealizing R T p (pattern R T p v) w →
      pattern R T p w = pattern R T p v ∧ ∀ m, ∀ e ∈ route R T p (w m), e.2 ≤ p := by
  have hTree : T.IsTree := hT.1
  set S : Finset (List (ℕ × ℕ)) := Finset.univ.image (fun m => route R T p (v m)) with hS
  have hpat : ∀ m, pattern R T p v m = normalize p S (route R T p (v m)) := fun m => rfl
  have hpatw : ∀ (w : Fin z → V) (m : Fin z), pattern R T p w m =
      normalize p (Finset.univ.image (fun m => route R T p (w m))) (route R T p (w m)) :=
    fun w m => rfl
  classical
  have hmemS : ∀ m, route R T p (v m) ∈ S := fun m =>
    Finset.mem_image_of_mem _ (Finset.mem_univ m)
  have hI : (abundantIndices p S).card ≤ p := by
    refine (L25.card_abund p S T.height ?_).trans (le_trans ?_ hz)
    · intro ϱ hϱ
      rw [hS, Finset.mem_image] at hϱ
      obtain ⟨m, -, rfl⟩ := hϱ
      rw [L25.route_length]
      exact L25.depth_le_height T _
    · apply Nat.mul_le_mul_right
      refine Finset.card_image_le.trans ?_
      simp
  -- abundant route entries of prefixes lie in the index set
  have hmemI : ∀ (u w : V) (m : Fin z) (t : List (ℕ × ℕ)), T.parent u = some w →
      route R T p (v m) = route R T p u ++ t →
      AbundantIn p (ptype R T p u) (ptype R T p w) →
      routeIndex R T p u ∈ abundantIndices p S := by
    intro u w m t hu hm hab
    rw [L25.mem_abund]
    obtain ⟨l, hl⟩ := L25.route_snoc R T p w
    have hru := L25.route_child R T p u w hu
    refine ⟨_, hmemS m, (route R T p w).length, (ptype R T p u, routeIndex R T p u), ?_, ?_, rfl⟩
    · rw [hm, hru]; simp
    · rw [hm, L25.EA_prefix p _ t _ (by rw [hru]; simp), hru, hl]
      exact (L25.EA_last p l _ _).2 hab
  -- existence of the normalised vertices
  have hE : ∀ u, (∃ m t, route R T p (v m) = route R T p u ++ t) →
      ∃ u', route R T p u' = normalize p S (route R T p u) := by
    refine L25.forest_ind T _ ?_ ?_
    · intro u hu _
      exact ⟨u, (L25.norm_route_root R T p S u hu).symm⟩
    · rintro u w hu ih ⟨m, t, hm⟩
      obtain ⟨w', hw'⟩ := ih ⟨m, (ptype R T p u, routeIndex R T p u) :: t, by
        rw [hm, L25.route_child R T p u w hu]; simp⟩
      have htw : ptype R T p w' = ptype R T p w := by
        obtain ⟨l, hl⟩ := L25.route_snoc R T p w
        obtain ⟨l', hl'⟩ := L25.route_snoc R T p w'
        rw [hl, hl'] at hw'
        exact L25.norm_last_fst p S l l' _ _ hw'.symm
      have hmin := L25.count_min_eq R T p w w' htw.symm (ptype R T p u)
      rw [L25.norm_route_child R T p S u w hu]
      by_cases hab : AbundantIn p (ptype R T p u) (ptype R T p w)
      · rw [if_pos hab]
        have hmem := hmemI u w m t hu hm hab
        have h1 := L25.rank_pos (abundantIndices p S) hmem
        have h2 := (L25.rank_le_card (abundantIndices p S) (routeIndex R T p u)).trans hI
        have h3 := ((L25.abund_iff R T p w _).1 hab).2
        obtain ⟨c, hc1, hc2, hc3⟩ := L25.child_exists R T p w' (ptype R T p u) _ h1
          (by omega)
        exact ⟨c, by rw [L25.route_child R T p c w' hc1, hw', hc2, hc3]⟩
      · rw [if_neg hab]
        have hb := L25.ri_bounds R T p w u hu
        have hlt : typeCount R T p w (ptype R T p u) < p := by
          by_contra hn
          exact hab ((L25.abund_iff R T p w _).2 ⟨⟨u, hu, rfl⟩, not_lt.1 hn⟩)
        obtain ⟨c, hc1, hc2, hc3⟩ := L25.child_exists R T p w' (ptype R T p u)
          (routeIndex R T p u) hb.1 (by omega)
        exact ⟨c, by rw [L25.route_child R T p c w' hc1, hw', hc2, hc3]⟩
  -- non-abundant entries are at most p
  have hNA : ∀ u, ∀ (ℓ : ℕ) (e : ℕ × ℕ), (route R T p u)[ℓ]? = some e →
      ¬ EntryAbundant p (route R T p u) ℓ → e.2 ≤ p := by
    refine L25.forest_ind T _ ?_ ?_
    · intro u hu ℓ e he _
      rw [L25.route_root R T p u hu] at he
      cases ℓ with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at he
        rw [← he]; exact hp
      | succ ℓ => simp at he
    · intro u w hu ih ℓ e he hna
      have hru := L25.route_child R T p u w hu
      rw [hru] at he hna
      rcases lt_trichotomy ℓ (route R T p w).length with h | h | h
      · rw [List.getElem?_append_left h] at he
        rw [L25.EA_prefix p _ _ _ h] at hna
        exact ih ℓ e he hna
      · subst h
        rw [List.getElem?_append_right le_rfl] at he
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at he
        obtain ⟨l, hl⟩ := L25.route_snoc R T p w
        rw [hl] at hna
        have hna' : ¬ AbundantIn p (ptype R T p u) (ptype R T p w) :=
          fun hab => hna ((L25.EA_last p l _ _).2 hab)
        have hb := L25.ri_bounds R T p w u hu
        have hlt : typeCount R T p w (ptype R T p u) < p := by
          by_contra hn
          exact hna' ((L25.abund_iff R T p w _).2 ⟨⟨u, hu, rfl⟩, not_lt.1 hn⟩)
        rw [← he]
        show routeIndex R T p u ≤ p
        omega
      · rw [List.getElem?_eq_none (by simp; omega)] at he
        cases he
  refine ⟨?_, ?_⟩
  · have hch : ∀ m, ∃ u', route R T p u' = normalize p S (route R T p (v m)) := fun m =>
      hE (v m) ⟨m, [], by simp⟩
    choose w₀ hw₀ using hch
    refine ⟨w₀, fun m => by rw [hpat]; exact hw₀ m, ?_⟩
    intro y hy
    funext m
    exact L25.route_inj R T p hTree _ _ (by rw [hy m, hpat, hw₀ m])
  · intro w hw
    have hw' : ∀ m, route R T p (w m) = normalize p S (route R T p (v m)) := fun m => by
      rw [hw m, hpat]
    refine ⟨?_, ?_⟩
    · funext m
      rw [hpatw w m, hpat m]
      have hS' : Finset.univ.image (fun m => route R T p (w m)) = S.image (normalize p S) := by
        rw [hS, Finset.image_image]
        apply Finset.image_congr
        intro m _
        exact hw' m
      rw [hS', hw' m]
      exact L25.norm_idem p S _ (hmemS m)
    · intro m e he
      rw [hw' m] at he
      obtain ⟨ℓ, hℓ⟩ := List.getElem?_of_mem he
      rw [L25.norm_getElem?] at hℓ
      obtain ⟨e0, he0, rfl⟩ := Option.map_eq_some_iff.1 hℓ
      by_cases hab : EntryAbundant p (route R T p (v m)) ℓ
      · rw [if_pos hab]
        exact (L25.rank_le_card (abundantIndices p S) e0.2).trans hI
      · rw [if_neg hab]
        exact hNA (v m) ℓ e0 he0 hab
