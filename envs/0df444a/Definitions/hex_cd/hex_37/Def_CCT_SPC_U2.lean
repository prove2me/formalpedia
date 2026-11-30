-- Prove2me | Definitions.hex_cd.hex_37.Def_CCT_SPC_U2
-- name    : CCT_SPC_U2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:46:22.601327+00:00
-- url     : https://prove2.me/theorems/cd3710d7-9ff1-586f-94b8-62e299714800
-- title:
--   Schedule-and-packing word program, support unit 2
-- statement:
--   Support unit 2 of the verified realisation of the rooted schedule of Section 4 (with the packed joint oracle calls of Section 4.1) as a word program, used to prove `schedule_and_packing_realization`. It bundles the Lean modules `SPP1`, `SPP2`, `SPP3`.
--
--   **Formalization Note** Each module is wrapped in its own `section`; the unit only re-exports verified Lean code.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4 (the schedule: scales, probes, conditioning tests, batches) and Section 4.1 (packing joint oracle calls); verified word-program implementation.

import Definitions.hex_48.hex_cc.Def_CCT_SPB_U0

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPP

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP

theorem spp_key_sum {α : Type} (l : List α) (key : α → ℕ) (us : List ℕ) (g : α → ℕ)
    (hus : us.Nodup) (hk : ∀ a ∈ l, key a ∈ us) :
    (us.map fun u => ((l.filter fun a => key a = u).map g).sum).sum = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun b hb => hk b (List.mem_cons_of_mem _ hb))
    have ha := hk a List.mem_cons_self
    have : (us.map fun u => ((List.filter (fun b => decide (key b = u)) (a :: l)).map g).sum) =
        us.map (fun u => (if key a = u then g a else 0) + ((l.filter fun b => key b = u).map g).sum) := by
      apply List.map_congr_left
      intro u _
      by_cases h : key a = u <;> simp [h]
    rw [this, List.sum_map_add, ih', List.map_cons, List.sum_cons]
    congr 1
    rw [← List.sum_toFinset _ hus]
    rw [Finset.sum_ite_eq]
    simp [List.mem_toFinset.mpr ha]

theorem spp_filter_sum {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] (g : α → ℕ) :
    ((l.filter fun a => p a).map g).sum = (l.map fun a => if p a then g a else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

theorem spp_flatMap_sum {α β : Type} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem spp_ft_aux (l : List IntegerArc) : ∀ acc : List ℕ, acc.Nodup →
    (l.foldl (fun acc e => if e.tail ∈ acc then acc else acc ++ [e.tail]) acc).Nodup ∧
    ∀ u, u ∈ l.foldl (fun acc e => if e.tail ∈ acc then acc else acc ++ [e.tail]) acc ↔
      u ∈ acc ∨ ∃ e ∈ l, e.tail = u := by
  induction l with
  | nil => intro acc h; simp [h]
  | cons a l ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    by_cases h : a.tail ∈ acc
    · rw [if_pos h]
      obtain ⟨h1, h2⟩ := ih acc hacc
      refine ⟨h1, fun u => ?_⟩
      rw [h2]
      constructor
      · rintro (hu | ⟨e, he, rfl⟩)
        · exact Or.inl hu
        · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, rfl⟩
      · rintro (hu | ⟨e, he, rfl⟩)
        · exact Or.inl hu
        · rcases List.mem_cons.1 he with rfl | he
          · exact Or.inl h
          · exact Or.inr ⟨e, he, rfl⟩
    · rw [if_neg h]
      have hn : (acc ++ [a.tail]).Nodup := by
        rw [List.nodup_append]; simp [hacc]; intro x hx hxa; exact h (hxa ▸ hx)
      obtain ⟨h1, h2⟩ := ih _ hn
      refine ⟨h1, fun u => ?_⟩
      rw [h2]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ((hu | rfl) | ⟨e, he, rfl⟩)
        · exact Or.inl hu
        · exact Or.inr ⟨a, Or.inl rfl, rfl⟩
        · exact Or.inr ⟨e, Or.inr he, rfl⟩
      · rintro (hu | ⟨e, he | he, rfl⟩)
        · exact Or.inl (Or.inl hu)
        · subst he; exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨e, he, rfl⟩

theorem spp_ft_nodup (l : List IntegerArc) : (firstTails l).Nodup :=
  (spp_ft_aux l [] List.nodup_nil).1

theorem spp_mem_ft (l : List IntegerArc) (u : ℕ) : u ∈ firstTails l ↔ ∃ e ∈ l, e.tail = u := by
  have := (spp_ft_aux l [] List.nodup_nil).2 u
  simp only [List.not_mem_nil, false_or] at this
  exact this

theorem spp_mem_inArcs (G : IntegerInput) (r v : ℕ) (e : IntegerArc) :
    e ∈ inArcs G r v ↔ v ≠ r ∧ e ∈ G.arcs ∧ e.head = v ∧ e.tail ≠ v ∧ 0 < e.capacity := by
  unfold inArcs
  by_cases h : v = r
  · simp [h]
  · simp [h]

theorem spp_mem_prep (G : IntegerInput) (r : ℕ) (e : IntegerArc) :
    e ∈ prepArcs G r ↔ ∃ v < G.n, ∃ u ∈ firstTails (inArcs G r v),
      e = ⟨u, v, (((inArcs G r v).filter (fun e => e.tail = u)).map IntegerArc.capacity).sum⟩ := by
  unfold prepArcs
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨v, hv, u, hu, rfl⟩; exact ⟨v, hv, u, hu, rfl⟩
  · rintro ⟨v, hv, u, hu, rfl⟩; exact ⟨v, hv, u, hu, rfl⟩

theorem spp_sum (G : IntegerInput) (r : ℕ) (F : ℕ → ℕ → ℕ) :
    ((prepArcs G r).map fun e => F e.tail e.head * e.capacity).sum =
    (G.arcs.map fun e => if e.head < G.n ∧ e.head ≠ r ∧ e.tail ≠ e.head ∧ 0 < e.capacity then
      F e.tail e.head * e.capacity else 0).sum := by

  have inner : ∀ v, (((firstTails (inArcs G r v)).map fun u =>
      F u v * (((inArcs G r v).filter (fun e => e.tail = u)).map IntegerArc.capacity).sum)).sum =
      ((inArcs G r v).map fun e => F e.tail e.head * e.capacity).sum := by
    intro v
    rw [← spp_key_sum (inArcs G r v) IntegerArc.tail (firstTails (inArcs G r v))
      (fun e => F e.tail e.head * e.capacity) (spp_ft_nodup _)
      (fun a ha => (spp_mem_ft _ _).2 ⟨a, ha, rfl⟩)]
    congr 1
    apply List.map_congr_left
    intro u _
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro e he
    rw [List.mem_filter] at he
    have h1 := (spp_mem_inArcs G r v e).1 he.1
    have h2 : e.tail = u := by simpa using he.2
    simp [h1.2.2.1, h2]
  unfold prepArcs
  rw [spp_flatMap_sum]
  have step1 : ((List.range G.n).map fun v => (((firstTails (inArcs G r v)).map fun u =>
        (⟨u, v, (((inArcs G r v).filter (fun e => e.tail = u)).map IntegerArc.capacity).sum⟩ :
          IntegerArc)).map fun e => F e.tail e.head * e.capacity).sum) =
      (List.range G.n).map (fun v => ((inArcs G r v).map fun e => F e.tail e.head * e.capacity).sum) := by
    apply List.map_congr_left
    intro v _
    rw [← inner v, List.map_map]
    rfl
  rw [step1]

  let p : IntegerArc → Prop := fun e => e.head < G.n ∧ e.head ≠ r ∧ e.tail ≠ e.head ∧ 0 < e.capacity
  rw [← spp_filter_sum G.arcs p (fun e => F e.tail e.head * e.capacity)]
  rw [← spp_key_sum (G.arcs.filter fun a => p a) IntegerArc.head (List.range G.n)
      (fun e => F e.tail e.head * e.capacity) List.nodup_range (fun a ha => by
        rw [List.mem_filter] at ha; simp only [decide_eq_true_eq, p] at ha
        exact List.mem_range.2 ha.2.1)]
  congr 1
  apply List.map_congr_left
  intro v hv
  rw [List.mem_range] at hv
  congr 2
  rw [List.filter_filter]
  unfold inArcs
  by_cases hvr : v = r
  · rw [if_pos hvr]
    symm
    rw [List.filter_eq_nil_iff]
    intro e _
    simp only [p, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  · rw [if_neg hvr]
    apply List.filter_congr
    intro e _
    rw [Bool.eq_iff_iff]
    simp only [p, Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> intro h <;> omega

end ChenCapacityTerminals.Exact.SP.SPP


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPP

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP

theorem spp_prep_props (G : IntegerInput) (hG : G.Valid) (r : ℕ) (a : IntegerArc)
    (ha : a ∈ prepArcs G r) :
    a.tail < G.n ∧ a.head < G.n ∧ a.tail ≠ a.head ∧ a.head ≠ r ∧ 0 < a.capacity ∧
      ∃ e ∈ G.arcs, e.tail = a.tail ∧ e.head = a.head ∧ 0 < e.capacity := by
  obtain ⟨v, hv, u, hu, rfl⟩ := (spp_mem_prep G r a).1 ha
  obtain ⟨e, he, rfl⟩ := (spp_mem_ft _ _).1 hu
  obtain ⟨hvr, heG, hev, het, hec⟩ := (spp_mem_inArcs G r v e).1 he
  have hle : e.capacity ≤ (((inArcs G r v).filter (fun x => x.tail = e.tail)).map
      IntegerArc.capacity).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.mem_filter.2 ⟨he, by simp⟩))
  refine ⟨(hG.2 e heG).1, hv, het, hvr, lt_of_lt_of_le hec hle, e, heG, rfl, hev, hec⟩

theorem spp_prep_arc (G : IntegerInput) (r : ℕ) (e : IntegerArc) (he : e ∈ G.arcs)
    (hn : e.head < G.n) (hr : e.head ≠ r) (ht : e.tail ≠ e.head) (hc : 0 < e.capacity) :
    ∃ a ∈ prepArcs G r, a.tail = e.tail ∧ a.head = e.head ∧ 0 < a.capacity := by
  have hin : e ∈ inArcs G r e.head := (spp_mem_inArcs G r e.head e).2 ⟨hr, he, rfl, ht, hc⟩
  refine ⟨⟨e.tail, e.head, (((inArcs G r e.head).filter (fun x => x.tail = e.tail)).map
      IntegerArc.capacity).sum⟩, (spp_mem_prep G r _).2 ⟨e.head, hn, e.tail,
      (spp_mem_ft _ _).2 ⟨e, hin, rfl⟩, rfl⟩, rfl, rfl, ?_⟩
  exact lt_of_lt_of_le hc
    (List.le_sum_of_mem (List.mem_map_of_mem (List.mem_filter.2 ⟨hin, by simp⟩)))

theorem spp_cut_nat (H : IntegerInput) (X : Finset ℕ) :
    cut H.network X = (((H.arcs.map fun e =>
      (if e.tail ∈ Finset.range H.n \ X ∧ e.head ∈ X then 1 else 0) * e.capacity).sum : ℕ) : ℝ) := by
  unfold cut weight IntegerInput.network
  simp only [List.map_map]
  rw [Nat.cast_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply]
  split_ifs <;> simp

theorem spp_pairs (G : IntegerInput) (r : ℕ) :
    (prepArcs G r).map (fun e => (e.tail, e.head)) =
      (List.range G.n).flatMap fun v => (firstTails (inArcs G r v)).map fun u => (u, v) := by
  unfold prepArcs
  rw [List.map_flatMap]
  congr 1
  funext v
  rw [List.map_map]
  rfl

theorem spp_pairs_nodup (G : IntegerInput) (r : ℕ) :
    ((prepArcs G r).map (fun e => (e.tail, e.head))).Nodup := by
  rw [spp_pairs, List.nodup_flatMap]
  refine ⟨fun v _ => (spp_ft_nodup _).map (fun a b h => by simpa using h), ?_⟩
  refine List.Pairwise.imp_of_mem ?_ List.nodup_range
  intro a b _ _ hab
  simp only [Function.onFun]
  rw [List.disjoint_left]
  intro p hpa hpb
  simp only [List.mem_map] at hpa hpb
  obtain ⟨u, -, rfl⟩ := hpa
  obtain ⟨u', -, h⟩ := hpb
  exact hab (Prod.ext_iff.1 h).2.symm

theorem spp_len_eq_card {β : Type} [DecidableEq β] (s : Finset β) (q : β → Prop) [DecidablePred q] :
    (s.toList.filter fun x => q x).length = (s.filter q).card := by
  have hnd : (s.toList.filter fun x => q x).Nodup := (Finset.nodup_toList s).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext x
  simp

theorem spp_weight_pos (G : IntegerInput) (e : IntegerArc) (he : e ∈ G.arcs) (hc : 0 < e.capacity) :
    0 < weight G.network {e.tail} {e.head} := by
  unfold weight IntegerInput.network
  rw [List.map_map]
  have hnn : ∀ x ∈ G.arcs.map ((fun a : Arc =>
      if a.tail ∈ ({e.tail} : Finset ℕ) ∧ a.head ∈ ({e.head} : Finset ℕ) then a.capacity else 0) ∘
      fun a : IntegerArc => (⟨a.tail, a.head, (a.capacity : ℝ)⟩ : Arc)), 0 ≤ x := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
    simp only [Function.comp_apply]
    split_ifs <;> simp
  have hmem := List.mem_map_of_mem (f := (fun a : Arc =>
      if a.tail ∈ ({e.tail} : Finset ℕ) ∧ a.head ∈ ({e.head} : Finset ℕ) then a.capacity else 0) ∘
      fun a : IntegerArc => (⟨a.tail, a.head, (a.capacity : ℝ)⟩ : Arc)) he
  have := List.single_le_sum hnn _ hmem
  simp only [Function.comp_apply, Finset.mem_singleton, and_self, if_true] at this
  have hc' : (0 : ℝ) < e.capacity := by exact_mod_cast hc
  simp only [Finset.mem_singleton] at this ⊢
  linarith

theorem spp_count (G : IntegerInput) (hG : G.Valid) (r : ℕ) :
    (prepArcs G r).length ≤ (coalesce G.network G.n).arcs.length := by
  classical
  unfold coalesce
  simp only [List.length_map]
  rw [spp_len_eq_card]
  rw [← List.length_map (f := fun e : IntegerArc => (e.tail, e.head)),
    ← List.toFinset_card_of_nodup (spp_pairs_nodup G r)]
  apply Finset.card_le_card
  intro p hp
  rw [List.mem_toFinset, List.mem_map] at hp
  obtain ⟨a, ha, rfl⟩ := hp
  obtain ⟨h1, h2, h3, -, -, e, heG, het, heh, hec⟩ := spp_prep_props G hG r a ha
  rw [Finset.mem_filter]
  refine ⟨?_, h3, ?_, ?_⟩
  · show (a.tail, a.head) ∈ (G.network.vertices ×ˢ G.network.vertices)
    simp [IntegerInput.network, h1, h2]
  · simp only; omega
  · simp only
    rw [← het, ← heh]
    exact spp_weight_pos G e heG hec

theorem spp_cut (G : IntegerInput) (hG : G.Valid) (r : ℕ) (X : Finset ℕ)
    (hX : X ⊆ Finset.range G.n) (hr : r ∉ X) :
    cut (prepG G r).network X = cut G.network X := by
  rw [spp_cut_nat, spp_cut_nat]
  congr 1
  show ((prepArcs G r).map fun e => (fun u v => if u ∈ Finset.range G.n \ X ∧ v ∈ X then 1 else 0)
      e.tail e.head * e.capacity).sum = _
  refine (spp_sum G r (fun u v => if u ∈ Finset.range G.n \ X ∧ v ∈ X then 1 else 0)).trans ?_
  congr 1
  apply List.map_congr_left
  intro e he
  by_cases hc : e.head < G.n ∧ e.head ≠ r ∧ e.tail ≠ e.head ∧ 0 < e.capacity
  · rw [if_pos hc]
  · rw [if_neg hc]
    by_cases hF : e.tail ∈ Finset.range G.n \ X ∧ e.head ∈ X
    · by_cases h0 : e.capacity = 0
      · simp [h0]
      · exfalso; apply hc
        have hh := hF.2
        have ht := (Finset.mem_sdiff.1 hF.1).2
        exact ⟨Finset.mem_range.1 (hX hh), fun h => hr (h ▸ hh), fun h => ht (h ▸ hh),
          Nat.pos_of_ne_zero h0⟩
    · rw [if_neg hF, zero_mul]

theorem spp_tcap (G : IntegerInput) (r : ℕ) : tcap (prepG G r) ≤ tcap G := by
  unfold tcap prepG
  have h := spp_sum G r (fun _ _ => 1)
  simp only [one_mul] at h
  rw [show ((prepArcs G r).map IntegerArc.capacity) = (prepArcs G r).map fun e => e.capacity from rfl, h]
  apply List.sum_le_sum
  intro e _
  split_ifs <;> simp

theorem spp_reach (G : IntegerInput) (hG : G.Valid) (r : ℕ) (v : ℕ)
    (h : PositiveReachable G.network r v) : PositiveReachable (prepG G r).network r v := by
  unfold PositiveReachable at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a c _ hstep ih =>
    obtain ⟨e, he, het, heh, hec⟩ := hstep
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    simp only at het heh hec
    by_cases hcr : c = r
    · subst hcr; exact Relation.ReflTransGen.refl
    by_cases hac : a = c
    · subst hac; exact ih
    have hc' : 0 < e'.capacity := by exact_mod_cast hec
    obtain ⟨b, hb, hbt, hbh, hbc⟩ := spp_prep_arc G r e' he' (heh ▸ (hG.2 e' he').2)
      (by rw [heh]; exact hcr) (by rw [het, heh]; exact hac) hc'
    refine Relation.ReflTransGen.tail ih ⟨⟨b.tail, b.head, b.capacity⟩, List.mem_map_of_mem hb,
      by rw [hbt, het], by rw [hbh, heh], show (0:ℝ) < (b.capacity : ℝ) by exact_mod_cast hbc⟩

theorem spp_prepared (G : IntegerInput) (hG : G.Valid) (r : ℕ) (hr : r < G.n)
    (hreach : reachSet G r = Finset.range G.n) : Prepared (prepG G r).network r := by
  have hmemA : ∀ a ∈ (prepG G r).network.arcs, ∃ b ∈ prepArcs G r,
      a = ⟨b.tail, b.head, (b.capacity : ℝ)⟩ := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact ⟨b, hb, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := hmemA a ha
    obtain ⟨h1, h2, -⟩ := spp_prep_props G hG r b hb
    exact ⟨Finset.mem_range.2 h1, Finset.mem_range.2 h2, Nat.cast_nonneg _⟩
  · exact Finset.mem_range.2 hr
  · show 2 ≤ (Finset.range G.n).card; rw [Finset.card_range]; exact hG.1
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := hmemA a ha
    obtain ⟨-, -, h3, h4, h5, -⟩ := spp_prep_props G hG r b hb
    exact ⟨h3, h4, show (0:ℝ) < (b.capacity : ℝ) by exact_mod_cast h5⟩
  · show (((prepArcs G r).map fun e => (⟨e.tail, e.head, (e.capacity : ℝ)⟩ : Arc)).map
      fun e => (e.tail, e.head)).Nodup
    rw [List.map_map]
    exact spp_pairs_nodup G r
  · intro v hv
    have hv' : v ∈ reachSet G r := by rw [hreach]; exact hv
    simp only [reachSet, Finset.mem_filter] at hv'
    exact spp_reach G hG r v hv'.2

theorem spp_prep_final : PrepCorrect := by
  intro G r hG hr hreach
  refine ⟨rfl, spp_prepared G hG r hr hreach, fun X hX hrX => spp_cut G hG r X hX hrX, ?_, spp_tcap G r⟩
  unfold supportSize prepG
  simp only
  have := spp_count G hG r
  omega

end ChenCapacityTerminals.Exact.SP.SPP


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPP

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP

theorem spp_mem_reach (G : IntegerInput) (r v : ℕ) :
    v ∈ reachSet G r ↔ v < G.n ∧ PositiveReachable G.network r v := by
  simp [reachSet]

theorem spp_zero_final : ZeroCorrect := by
  intro G r hG hr hne
  set R := reachSet G r with hR
  have hRsub : R ⊆ Finset.range G.n := by
    intro v hv; exact Finset.mem_range.2 ((spp_mem_reach G r v).1 hv).1
  have hrR : r ∈ R := (spp_mem_reach G r r).2 ⟨hr, Relation.ReflTransGen.refl⟩
  have hcut0 : cut G.network (Finset.range G.n \ R) = 0 := by
    rw [spp_cut_nat]
    norm_cast
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    by_cases hF : e.tail ∈ Finset.range G.n \ (Finset.range G.n \ R) ∧ e.head ∈ Finset.range G.n \ R
    · rw [if_pos hF, one_mul]
      by_contra h0
      have htR : e.tail ∈ R := by
        have := hF.1; simp only [Finset.mem_sdiff, Finset.mem_range, not_and, not_not] at this
        exact this.2 this.1
      have hhR : e.head ∉ R := (Finset.mem_sdiff.1 hF.2).2
      apply hhR
      refine (spp_mem_reach G r _).2 ⟨(hG.2 e he).2, ?_⟩
      refine Relation.ReflTransGen.tail ((spp_mem_reach G r _).1 htR).2
        ⟨⟨e.tail, e.head, (e.capacity : ℝ)⟩, List.mem_map_of_mem he, rfl, rfl, ?_⟩
      show (0 : ℝ) < (e.capacity : ℝ)
      exact_mod_cast Nat.pos_of_ne_zero h0
    · rw [if_neg hF, zero_mul]
  refine ⟨⟨by simpa [IntegerInput.network] using Finset.sdiff_subset, ?_, ?_⟩, ?_⟩
  · rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [Finset.sdiff_eq_empty_iff_subset] at h
    exact hne (Finset.Subset.antisymm hRsub h)
  · intro h; exact (Finset.mem_sdiff.1 h).2 hrR
  · intro Y _
    rw [hcut0, spp_cut_nat]
    exact Nat.cast_nonneg _

end ChenCapacityTerminals.Exact.SP.SPP


end


