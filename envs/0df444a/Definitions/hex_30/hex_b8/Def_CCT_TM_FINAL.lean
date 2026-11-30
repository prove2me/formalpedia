-- Prove2me | Definitions.hex_30.hex_b8.Def_CCT_TM_FINAL
-- name    : CCT_TM_FINAL
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:18:10.332915+00:00
-- url     : https://prove2.me/theorems/30b85f1c-5b79-588f-9292-5d5054870742
-- title:
--   Terminal machine: final phase
-- statement:
--   Verification of the final phase of the Section 2 construction: sorted tails of unchanged sources, full groups of size $d$, greedy cover, probe indicators and final guide parents.
--
--   **Formalization Note** Support unit for the verified terminal machine (`terminal_machine_realization`).
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (STOC 2027 paper 665), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/665.pdf, Section 2 (2.1 forming parts, 2.2 common predecessors, 2.3 mass separators), word-RAM implementation for terminal_machine_realization.

import Definitions.hex_6d.hex_69.Def_CCT_TM_BASE

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

section FnMath

variable {n m : ℕ} {T H Cp : ℕ → ℕ} {thr : ℕ → Prop}

theorem fn_MR_refl (p : ℕ → ℕ) (x : ℕ) : MR n m T H Cp thr p x x :=
  ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

theorem fn_MR_symm {p : ℕ → ℕ} {x y : ℕ} (h : MR n m T H Cp thr p x y) :
    MR n m T H Cp thr p y x := ⟨h.2, h.1⟩

theorem fn_MR_trans {p : ℕ → ℕ} {x y z : ℕ} (h1 : MR n m T H Cp thr p x y)
    (h2 : MR n m T H Cp thr p y z) : MR n m T H Cp thr p x z :=
  ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

theorem fn_heavy_unique {p : ℕ → ℕ} {x h1 h2 : ℕ} (H1 : Heavy n m T H Cp thr p x h1)
    (H2 : Heavy n m T H Cp thr p x h2) : h1 = h2 := by
  rcases H1.2.2 h2 H2.1 H2.2.1 with a | ⟨a, b⟩ <;>
    rcases H2.2.2 h1 H1.1 H1.2.1 with c | ⟨c, e⟩ <;> omega

theorem fn_heavy_of_MR {p : ℕ → ℕ} {x y h : ℕ} (Hh : Heavy n m T H Cp thr p x h)
    (hxy : MR n m T H Cp thr p x y) : Heavy n m T H Cp thr p y h :=
  ⟨Hh.1, fn_MR_trans (fn_MR_symm hxy) Hh.2.1, fun z hz hyz => Hh.2.2 z hz (fn_MR_trans hxy hyz)⟩

variable {p p' : ℕ → ℕ}

theorem fn_heavy_rep (hM : MergeMap n m T H Cp thr p p') {y : ℕ} (hy : y < n) (hyy : p y = y) :
    Heavy n m T H Cp thr p y (p' y) := by
  have := hM y hy; rwa [hyy] at this

theorem fn_final_rep (hM : MergeMap n m T H Cp thr p p') {x : ℕ} (hx : x < n) (hxx : p' x = x) :
    p x = x := by
  have h := (hM x hx).1; rw [hxx] at h; exact h.2

theorem fn_p'_eq_iff (hM : MergeMap n m T H Cp thr p p') {x y : ℕ} (hy : y < n) (hyy : p y = y)
    (hx : x < n) (hxx : p' x = x) : p' y = x ↔ MR n m T H Cp thr p x y := by
  constructor
  · intro e; have h := (fn_heavy_rep hM hy hyy).2.1; rw [e] at h; exact fn_MR_symm h
  · intro hm
    have hx' := fn_heavy_rep hM hx (fn_final_rep hM hx hxx); rw [hxx] at hx'
    exact fn_heavy_unique (fn_heavy_rep hM hy hyy) (fn_heavy_of_MR hx' hm)

open Classical in
theorem fn_genuine_iff (hM : MergeMap n m T H Cp thr p p') {x : ℕ} (hx : x < n) (hxx : p' x = x) :
    GenuineAt n m T H Cp thr p x ↔
      1 < ((Finset.range n).filter (fun y => p y = y ∧ p' y = x)).card := by
  have hpx := fn_final_rep hM hx hxx
  have hxm : x ∈ (Finset.range n).filter (fun y => p y = y ∧ p' y = x) := by
    simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hx, hpx, hxx⟩
  rw [Finset.one_lt_card]
  constructor
  · rintro ⟨y, ⟨hy, hyy⟩, hne, hm⟩
    refine ⟨x, hxm, y, ?_, fun e => hne e.symm⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hy, hyy, (fn_p'_eq_iff hM hy hyy hx hxx).2 hm⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    by_cases hax : a = x
    · rw [hax] at hab
      exact ⟨b, ⟨hb.1, hb.2.1⟩, fun e => hab e.symm, (fn_p'_eq_iff hM hb.1 hb.2.1 hx hxx).1 hb.2.2⟩
    · exact ⟨a, ⟨ha.1, ha.2.1⟩, hax, (fn_p'_eq_iff hM ha.1 ha.2.1 hx hxx).1 ha.2.2⟩

theorem fn_mem_newSrc (hM : MergeMap n m T H Cp thr p p') {v : ℕ} :
    v ∈ newSrc n m T H Cp thr p ↔
      v < n ∧ p v = v ∧ p' v = v ∧ GenuineAt n m T H Cp thr p v ∧ SourceAt n m T H Cp thr p v := by
  unfold newSrc
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hv, ⟨_, hpv⟩, hH, hG, hS⟩
    exact ⟨hv, hpv, fn_heavy_unique (fn_heavy_rep hM hv hpv) hH, hG, hS⟩
  · rintro ⟨hv, hpv, hp'v, hG, hS⟩
    have := fn_heavy_rep hM hv hpv; rw [hp'v] at this
    exact ⟨hv, ⟨hv, hpv⟩, this, hG, hS⟩

theorem fn_thrOf_pos {LN LD d w : ℕ} (h : thrOf LN LD d w) : 0 < w := by
  by_contra hw
  have : w = 0 := by omega
  subst this
  have : (LN : ℤ) < 0 := by simpa [thrOf] using h
  omega

theorem fn_wsum_le (p : ℕ → ℕ) (u y : ℕ) : wsum m T H Cp p u y ≤ ∑ j ∈ Finset.range m, Cp j :=
  Finset.sum_le_sum (fun j _ => by split_ifs <;> omega)

theorem fn_parent_exists (hM : MergeMap n m T H Cp thr p p') (hthr : ∀ w, thr w → 0 < w)
    {NR : ℕ} {ru rc rw : ℕ → ℕ} (hR : RecordsOK n m T H Cp p NR ru rc rw) {q : ℕ} (hq : q < n)
    (hqq : p' q = q) (hns : ¬ SourceAt n m T H Cp thr p q) :
    ∃ i < NR, p' (rc i) = q ∧ p' (p (ru i)) ≠ q ∧ thr (rw i) := by
  unfold SourceAt at hns
  push Not at hns
  obtain ⟨y, z, ⟨hy, hyy⟩, ⟨hz, hzz⟩, hqz, ⟨hyz, u, hu, hpu, hth⟩, hqy⟩ := hns
  obtain ⟨i, hi, hru, hrc⟩ := (hR.2.2 u z).1
    ⟨hu, ⟨hz, hzz⟩, by rw [hpu]; exact fun e => hyz e.symm, hthr _ hth⟩
  refine ⟨i, hi, ?_, ?_, ?_⟩
  · rw [hrc]; exact (fn_p'_eq_iff hM hz hzz hq hqq).2 hqz
  · rw [hru, hpu]; intro e; exact hqy ((fn_p'_eq_iff hM hy hyy hq hqq).1 e)
  · rw [hR.2.1 i hi, hru, hrc]; exact hth

theorem fn_rec_facts {NR : ℕ} {ru rc rw : ℕ → ℕ} (hR : RecordsOK n m T H Cp p NR ru rc rw)
    {i : ℕ} (hi : i < NR) :
    ru i < n ∧ IsRep n p (rc i) ∧ rc i ≠ p (ru i) ∧ 0 < wsum m T H Cp p (ru i) (rc i) :=
  (hR.2.2 (ru i) (rc i)).2 ⟨i, hi, rfl, rfl⟩

theorem fn_witness (hp : RepMap n p) {NR : ℕ} {ru rc rw : ℕ → ℕ}
    (hR : RecordsOK n m T H Cp p NR ru rc rw) {i : ℕ} (hi : i < NR)
    (h1 : p' (p (ru i)) ≠ p' (rc i)) (h2 : thr (rw i)) :
    ru i < n ∧ ∃ a c, IsRep n p a ∧ IsRep n p c ∧ p (ru i) = a ∧ p' a ≠ p' (rc i) ∧
      p' c = p' (rc i) ∧ thr (wsum m T H Cp p (ru i) c) := by
  obtain ⟨hu, hc, -, -⟩ := fn_rec_facts hR hi
  refine ⟨hu, p (ru i), rc i, ⟨(hp _ hu).1, (hp _ hu).2⟩, hc, rfl, h1, rfl, ?_⟩
  rw [← hR.2.1 i hi]; exact h2

theorem fn_source_no_rec (hp : RepMap n p) (hp' : RepMap n p') (hM : MergeMap n m T H Cp thr p p')
    {NR : ℕ} {ru rc rw : ℕ → ℕ} (hR : RecordsOK n m T H Cp p NR ru rc rw) {i : ℕ} (hi : i < NR)
    (h1 : p' (p (ru i)) ≠ p' (rc i)) (h2 : thr (rw i))
    (hS : SourceAt n m T H Cp thr p (p' (rc i))) : False := by
  obtain ⟨hu, ⟨hc, hcc⟩, -, -⟩ := fn_rec_facts hR hi
  have hq := hp' _ hc
  have hqc : MR n m T H Cp thr p (p' (rc i)) (rc i) := (fn_p'_eq_iff hM hc hcc hq.1 hq.2).1 rfl
  have hQE : QE n m T H Cp thr p (p (ru i)) (rc i) := by
    refine ⟨fun e => h1 (by rw [e]), ru i, hu, rfl, ?_⟩
    rw [← hR.2.1 i hi]; exact h2
  have ha : IsRep n p (p (ru i)) := ⟨(hp _ hu).1, (hp _ hu).2⟩
  exact h1 ((fn_p'_eq_iff hM ha.1 ha.2 hq.1 hq.2).2 (hS _ _ ha ⟨hc, hcc⟩ hqc hQE))

end FnMath

section Tails

variable {n m : ℕ} {T H Cp : ℕ → ℕ} {p : ℕ → ℕ}
variable {NR : ℕ} {ru rc rw : ℕ → ℕ} {sel : List ℕ} {σ : ℕ → ℕ} {S : ℕ}

def fn_e (sel : List ℕ) (σ : ℕ → ℕ) (j : ℕ) : ℕ := sel.getD (σ j) 0

def fn_tl (ru rc : ℕ → ℕ) (sel : List ℕ) (σ : ℕ → ℕ) (x : ℕ) : List ℕ :=
  ((List.range sel.length).filter (fun j => rc (fn_e sel σ j) = x)).map (fun j => ru (fn_e sel σ j))

structure fn_SelOK (NR : ℕ) (rc rw : ℕ → ℕ) (Uf : ℕ → Prop) (sel : List ℕ) (σ : ℕ → ℕ) (S : ℕ) :
    Prop where
  nd : sel.Nodup
  mem : ∀ i, i ∈ sel ↔ i < NR ∧ Uf (rc i)
  slt : ∀ j < sel.length, σ j < sel.length
  snd : ((List.range sel.length).map σ).Nodup
  sorted : ∀ j1 j2, j1 < j2 → j2 < sel.length →
    rc (sel.getD (σ j1) 0) * (S + 1) + (S - rw (sel.getD (σ j1) 0)) ≤
      rc (sel.getD (σ j2) 0) * (S + 1) + (S - rw (sel.getD (σ j2) 0))

variable {Uf : ℕ → Prop}

theorem fn_e_mem (h : fn_SelOK NR rc rw Uf sel σ S) {j : ℕ} (hj : j < sel.length) :
    fn_e sel σ j ∈ sel := by
  unfold fn_e; rw [List.getD_eq_getElem _ _ (h.slt j hj)]; exact List.getElem_mem _

theorem fn_e_inj (h : fn_SelOK NR rc rw Uf sel σ S) {j1 j2 : ℕ} (h1 : j1 < sel.length)
    (h2 : j2 < sel.length) (e : fn_e sel σ j1 = fn_e sel σ j2) : j1 = j2 := by
  unfold fn_e at e
  rw [List.getD_eq_getElem _ _ (h.slt j1 h1), List.getD_eq_getElem _ _ (h.slt j2 h2),
    h.nd.getElem_inj_iff] at e
  exact List.inj_on_of_nodup_map h.snd (List.mem_range.2 h1) (List.mem_range.2 h2) e

theorem fn_e_surj (h : fn_SelOK NR rc rw Uf sel σ S) {i : ℕ} (hi : i ∈ sel) :
    ∃ j < sel.length, fn_e sel σ j = i := by
  classical
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hi
  have hsub : (Finset.range sel.length).image σ ⊆ Finset.range sel.length := by
    intro y hy; simp only [Finset.mem_image, Finset.mem_range] at hy ⊢
    obtain ⟨j, hj, rfl⟩ := hy; exact h.slt j hj
  have hcard : ((Finset.range sel.length).image σ).card = sel.length := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb e
    exact List.inj_on_of_nodup_map h.snd (List.mem_range.2 (Finset.mem_range.1 ha))
      (List.mem_range.2 (Finset.mem_range.1 hb)) e
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range])
  have : t ∈ (Finset.range sel.length).image σ := by rw [heq]; exact Finset.mem_range.2 ht
  obtain ⟨j, hj, e⟩ := Finset.mem_image.1 this
  refine ⟨j, Finset.mem_range.1 hj, ?_⟩
  unfold fn_e; rw [e, List.getD_eq_getElem _ _ ht]

theorem fn_mem_tl {x u : ℕ} :
    u ∈ fn_tl ru rc sel σ x ↔ ∃ j < sel.length, rc (fn_e sel σ j) = x ∧ ru (fn_e sel σ j) = u := by
  unfold fn_tl
  simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨j, ⟨hj, e1⟩, e2⟩; exact ⟨j, hj, e1, e2⟩
  · rintro ⟨j, hj, e1, e2⟩; exact ⟨j, ⟨hj, e1⟩, e2⟩

theorem fn_tl_nodup (h : fn_SelOK NR rc rw Uf sel σ S)
    (hnd : ((List.range NR).map (fun i => (ru i, rc i))).Nodup) (x : ℕ) :
    (fn_tl ru rc sel σ x).Nodup := by
  unfold fn_tl
  refine List.Nodup.map_on ?_ ((List.nodup_range).filter _)
  intro a ha b hb e
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at ha hb
  have hea := (h.mem _).1 (fn_e_mem h ha.1)
  have heb := (h.mem _).1 (fn_e_mem h hb.1)
  have : fn_e sel σ a = fn_e sel σ b :=
    List.inj_on_of_nodup_map hnd (List.mem_range.2 hea.1) (List.mem_range.2 heb.1)
      (by simp only [Prod.mk.injEq]; exact ⟨e, ha.2.trans hb.2.symm⟩)
  exact fn_e_inj h ha.1 hb.1 this

theorem fn_tl_nil (h : fn_SelOK NR rc rw Uf sel σ S) {x : ℕ} (hx : ¬ Uf x) :
    fn_tl ru rc sel σ x = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro u hu
  obtain ⟨j, hj, e1, -⟩ := fn_mem_tl.1 hu
  have := ((h.mem _).1 (fn_e_mem h hj)).2
  rw [e1] at this; exact hx this

theorem fn_tl_lt (h : fn_SelOK NR rc rw Uf sel σ S) (hR : RecordsOK n m T H Cp p NR ru rc rw)
    {x u : ℕ} (hu : u ∈ fn_tl ru rc sel σ x) : u < n := by
  obtain ⟨j, hj, -, rfl⟩ := fn_mem_tl.1 hu
  exact (fn_rec_facts hR ((h.mem _).1 (fn_e_mem h hj)).1).1

theorem fn_tl_sorted (h : fn_SelOK NR rc rw Uf sel σ S) (hR : RecordsOK n m T H Cp p NR ru rc rw)
    (hS : ∀ i < NR, rw i ≤ S) {x : ℕ} (hUx : Uf x) (hx : IsRep n p x) :
    SortedTl n m T H Cp p x (fn_tl ru rc sel σ x) := by
  refine ⟨fn_tl_nodup h hR.1 x, fun u => ?_, ?_⟩
  · rw [fn_mem_tl]
    constructor
    · rintro ⟨j, hj, e1, rfl⟩
      have hi := ((h.mem _).1 (fn_e_mem h hj)).1
      obtain ⟨h1, -, h3, h4⟩ := fn_rec_facts hR hi
      rw [e1] at h3 h4
      exact ⟨h1, fun e => h3 e.symm, h4⟩
    · rintro ⟨hu, hpu, hw⟩
      obtain ⟨i, hi, e1, e2⟩ := (hR.2.2 u x).1 ⟨hu, hx, fun e => hpu e.symm, hw⟩
      have hsel : i ∈ sel := (h.mem i).2 ⟨hi, by rw [e2]; exact hUx⟩
      obtain ⟨j, hj, ej⟩ := fn_e_surj h hsel
      exact ⟨j, hj, by rw [ej, e2], by rw [ej, e1]⟩
  · unfold fn_tl
    rw [List.pairwise_map, List.pairwise_filter]
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro a b ha hb hab hxa hxb
    simp only [decide_eq_true_eq] at hxa hxb
    have hb' := List.mem_range.1 hb
    have hso := h.sorted a b hab hb'
    have hia := ((h.mem _).1 (fn_e_mem h (by omega : a < sel.length))).1
    have hib := ((h.mem _).1 (fn_e_mem h hb')).1
    have wa := hR.2.1 _ hia
    have wb := hR.2.1 _ hib
    have sa := hS _ hia
    have sb := hS _ hib
    unfold fn_e at hxa hxb wa wb sa sb
    rw [hxa, hxb] at hso
    rw [hxa] at wa; rw [hxb] at wb
    have := (Nat.add_le_add_iff_left).1 hso
    unfold fn_e
    rw [← wa, ← wb]; omega

end Tails

section Chunks

def fn_chunks (d M : ℕ) (L : List ℕ) : List (Finset ℕ) :=
  (List.range M).map (fun g => ((List.range d).map (fun k => L.getD (g * d + k) 0)).toFinset)

def fn_FL (d : ℕ) (ls : List (List ℕ)) : List ℕ := ls.flatMap (fun l => l.take (l.length / d * d))

def fn_NG (d : ℕ) (ls : List (List ℕ)) : ℕ := (ls.map (fun l => l.length / d)).sum

theorem fn_lt_mul {g a d k : ℕ} (hg : g < a) (hk : k < d) : g * d + k < a * d := by
  have : (g + 1) * d ≤ a * d := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at this; omega

theorem fn_chunks_append {d a b : ℕ} {L1 L2 : List ℕ} (hL : L1.length = a * d) :
    fn_chunks d (a + b) (L1 ++ L2) = fn_chunks d a L1 ++ fn_chunks d b L2 := by
  unfold fn_chunks
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left; intro g hg
    congr 1; apply List.map_congr_left; intro k hk
    have hlt : g * d + k < L1.length := by
      rw [hL]; exact fn_lt_mul (List.mem_range.1 hg) (List.mem_range.1 hk)
    rw [List.getD_append _ _ _ _ hlt]
  · apply List.map_congr_left; intro g _
    simp only [Function.comp_apply]
    congr 1; apply List.map_congr_left; intro k _
    rw [List.getD_append_right _ _ _ _ (by rw [hL, Nat.add_mul]; omega), hL, Nat.add_mul]
    congr 1; omega

theorem fn_take_len (d : ℕ) (l : List ℕ) : (l.take (l.length / d * d)).length = l.length / d * d := by
  rw [List.length_take]; exact min_eq_left (Nat.div_mul_le_self _ _)

theorem fn_chunks_full {d : ℕ} (l : List ℕ) :
    fn_chunks d (l.length / d) (l.take (l.length / d * d)) = fullGroups d l := by
  unfold fn_chunks fullGroups
  apply List.map_congr_left; intro i hi
  have hi' := List.mem_range.1 hi
  have hq : (i + 1) * d ≤ l.length := by
    have : (i + 1) * d ≤ l.length / d * d := Nat.mul_le_mul_right _ (by omega)
    exact le_trans this (Nat.div_mul_le_self _ _)
  rw [Nat.succ_mul] at hq
  congr 1
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_take, List.length_drop]; omega
  · intro k h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    rw [List.getD_eq_getElem _ _ (by rw [fn_take_len]; exact fn_lt_mul hi' h1), List.getElem_take]

theorem fn_FL_length (d : ℕ) (ls : List (List ℕ)) : (fn_FL d ls).length = fn_NG d ls * d := by
  induction ls with
  | nil => simp [fn_FL, fn_NG]
  | cons l ls ih =>
    simp only [fn_FL, fn_NG, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons] at ih ⊢
    rw [fn_take_len, ih, Nat.add_mul]

theorem fn_chunks_flat {d : ℕ} (ls : List (List ℕ)) :
    fn_chunks d (fn_NG d ls) (fn_FL d ls) = ls.flatMap (fullGroups d) := by
  induction ls with
  | nil => simp [fn_chunks, fn_FL, fn_NG]
  | cons l ls ih =>
    have e1 : fn_FL d (l :: ls) = l.take (l.length / d * d) ++ fn_FL d ls := by
      simp [fn_FL, List.flatMap_cons]
    have e2 : fn_NG d (l :: ls) = l.length / d + fn_NG d ls := by simp [fn_NG]
    rw [e1, e2, fn_chunks_append (fn_take_len d l), fn_chunks_full, ih, List.flatMap_cons]

theorem fn_FL_distinct {d : ℕ} (ls : List (List ℕ)) (hnd : ∀ l ∈ ls, l.Nodup) :
    ∀ g < fn_NG d ls, ∀ k1 < d, ∀ k2 < d,
      (fn_FL d ls).getD (g * d + k1) 0 = (fn_FL d ls).getD (g * d + k2) 0 → k1 = k2 := by
  induction ls with
  | nil => intro g hg; simp [fn_NG] at hg
  | cons l ls ih =>
    intro g hg k1 hk1 k2 hk2 e
    have e1 : fn_FL d (l :: ls) = l.take (l.length / d * d) ++ fn_FL d ls := by
      simp [fn_FL, List.flatMap_cons]
    have e2 : fn_NG d (l :: ls) = l.length / d + fn_NG d ls := by simp [fn_NG]
    rw [e1] at e; rw [e2] at hg
    have hlen := fn_take_len d l
    by_cases hgq : g < l.length / d
    · have i1 := fn_lt_mul hgq hk1
      have i2 := fn_lt_mul hgq hk2
      rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega),
        List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
        ((hnd l (by simp)).sublist (List.take_sublist _ _)).getElem_inj_iff] at e
      omega
    · have hq : l.length / d * d ≤ g * d := Nat.mul_le_mul_right _ (by omega)
      rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
        hlen] at e
      have h1 : g * d + k1 - l.length / d * d = (g - l.length / d) * d + k1 := by
        rw [Nat.sub_mul]; omega
      have h2 : g * d + k2 - l.length / d * d = (g - l.length / d) * d + k2 := by
        rw [Nat.sub_mul]; omega
      rw [h1, h2] at e
      exact ih (fun l' hl' => hnd l' (by simp [hl'])) _ (by omega) k1 hk1 k2 hk2 e

theorem fn_FL_mem {d : ℕ} {ls : List (List ℕ)} {u : ℕ} (hu : u ∈ fn_FL d ls) : ∃ l ∈ ls, u ∈ l := by
  unfold fn_FL at hu
  obtain ⟨l, hl, hu⟩ := List.mem_flatMap.1 hu
  exact ⟨l, hl, List.mem_of_mem_take hu⟩

theorem fn_flatMap_filter {α β : Type} (l : List α) (P : α → Prop) [DecidablePred P]
    (f : α → List β) (h : ∀ x ∈ l, ¬ P x → f x = []) : (l.filter P).flatMap f = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih (fun x hx => h x (by simp [hx]))
    by_cases ha : P a
    · rw [List.filter_cons_of_pos (by simpa using ha), List.flatMap_cons, List.flatMap_cons, ih']
    · rw [List.filter_cons_of_neg (by simpa using ha), List.flatMap_cons, h a (by simp) ha, ih']
      rfl

end Chunks

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def fI : Fin NV := 20
def fC : Fin NV := 21
def fT : Fin NV := 22
def fY : Fin NV := 23
def fW : Fin NV := 24
def fD : Fin NV := 25
def fZ : Fin NV := 26
def fS : Fin NV := 27
def fS1 : Fin NV := 28
def fN : Fin NV := 29
def fA : Fin NV := 30
def fL : Fin NV := 31
def fJ : Fin NV := 32
def fCJ : Fin NV := 33
def fG : Fin NV := 34
def fK : Fin NV := 35
def fCnt : Fin NV := 36
def fX : Fin NV := 37

def fn_ifEq (x y d : Fin NV) (a b : HS) : HS :=
  seqs [.sub d x y, .ite d b (seqs [.sub d y x, .ite d b a])]

def fn_ifLt (x y d : Fin NV) (a b : HS) : HS := seqs [.sub d x y, .ite d a b]

theorem fn_setv_setv (A : ISt) (x : Fin NV) (w w' : ℤ) : (A.setv x w).setv x w' = A.setv x w' := by
  simp only [ISt.setv, Function.update_idem]

section Wp

variable {K : ℕ}

theorem fn_wp_ifEq (x y d : Fin NV) (hxd : x ≠ d) (hyd : y ≠ d) (a b : HS) (Q : ISt → Prop)
    (B : ISt) (h : |B.v x - B.v y| ≤ (K : ℤ))
    (ha : B.v x = B.v y → ∀ w, wp K a Q (B.setv d w))
    (hb : B.v x ≠ B.v y → ∀ w, wp K b Q (B.setv d w)) : wp K (fn_ifEq x y d a b) Q B := by
  have h' : |B.v y - B.v x| ≤ (K : ℤ) := by rw [abs_sub_comm]; exact h
  simp only [fn_ifEq, seqs, wp, ISt.setv_v, if_true, if_neg hxd, if_neg hyd]
  refine ⟨h, fun hc => hb (by omega) _, fun hc => ⟨h', fun hc2 => ?_, fun hc2 => ?_⟩⟩
  · rw [fn_setv_setv]; exact hb (by omega) _
  · rw [fn_setv_setv]; exact ha (by omega) _

theorem fn_wp_ifLt (x y d : Fin NV) (a b : HS) (Q : ISt → Prop)
    (B : ISt) (h : |B.v x - B.v y| ≤ (K : ℤ))
    (ha : B.v x < B.v y → ∀ w, wp K a Q (B.setv d w))
    (hb : ¬ B.v x < B.v y → ∀ w, wp K b Q (B.setv d w)) : wp K (fn_ifLt x y d a b) Q B := by
  simp only [fn_ifLt, seqs, wp, ISt.setv_v, if_true]
  exact ⟨h, fun hc => ha (by omega) _, fun hc => hb (by omega) _⟩

end Wp

theorem fn_Fr_refl (vs : List (Fin NV)) (as : List (Fin NA)) (A : ISt) : Fr vs as A A :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩

theorem fn_Fr_trans {vs : List (Fin NV)} {as : List (Fin NA)} {A B C : ISt} (h1 : Fr vs as A B)
    (h2 : Fr vs as B C) : Fr vs as A C :=
  ⟨fun x hx => (h2.1 x hx).trans (h1.1 x hx), fun t ht => (h2.2.1 t ht).trans (h1.2.1 t ht),
    h2.2.2.trans h1.2.2⟩

theorem fn_Fr_setv {vs : List (Fin NV)} {as : List (Fin NA)} {A B : ISt} (h : Fr vs as A B)
    (x : Fin NV) (hx : x ∈ vs) (w : ℤ) : Fr vs as A (B.setv x w) :=
  ⟨fun y hy => by simp only [ISt.setv_v]; rw [if_neg (fun e : y = x => hy (e ▸ hx))]; exact h.1 y hy,
    h.2.1, h.2.2⟩

theorem fn_Fr_seta {vs : List (Fin NV)} {as : List (Fin NA)} {A B : ISt} (h : Fr vs as A B)
    (t : Fin NA) (ht : t ∈ as) (k : ℕ) (w : ℤ) : Fr vs as A (B.seta t k w) :=
  ⟨h.1, fun s hs => by
    funext l; simp only [ISt.seta_a]; rw [if_neg (fun e : s = t ∧ l = k => hs (e.1 ▸ ht))]
    exact congrFun (h.2.1 s hs) l, h.2.2⟩

theorem fn_Fr_mono {vs vs' : List (Fin NV)} {as as' : List (Fin NA)} {A B : ISt} (h : Fr vs as A B)
    (hv : ∀ x ∈ vs, x ∈ vs') (ha : ∀ t ∈ as, t ∈ as') : Fr vs' as' A B :=
  ⟨fun x hx => h.1 x (fun h' => hx (hv x h')), fun t ht => h.2.1 t (fun h' => ht (ha t h')), h.2.2⟩

theorem fn_win {K R : ℕ} (h : Room K R) {i : ℤ} (h0 : 0 ≤ i) (hi : i ≤ R) : IWin K i := by
  unfold IWin Room at *; refine ⟨h0, ?_⟩; omega

theorem fn_abs {K R : ℕ} (h : Room K R) {z : ℤ} (hz : |z| ≤ R) : |z| ≤ (K : ℤ) := by
  unfold Room at h; have : (R : ℤ) ≤ K := by exact_mod_cast (by omega : R ≤ K)
  omega

theorem fn_absN {K : ℕ} {z : ℤ} {R : ℕ} (hR : R ≤ K) (h0 : 0 ≤ z) (hz : z ≤ R) : |z| ≤ (K : ℤ) := by
  rw [abs_of_nonneg h0]; exact le_trans hz (by exact_mod_cast hR)

theorem fn_for {K : ℕ} (i c lim : Fin NV) (hic : i ≠ c) (hli : lim ≠ i) (hlc : lim ≠ c)
    (hoi : vONE ≠ i) (hoc : vONE ≠ c) (body : HS) (N : ℕ) (Inv : ℕ → ISt → Prop) (A : ISt)
    (hN : A.v lim = N) (hone : A.v vONE = 1) (hK : N + 1 ≤ K)
    (hInv : ∀ k B w, Inv k B → Inv k (B.setv i w) ∧ Inv k (B.setv c w)) (h0 : Inv 0 A)
    (hstep : ∀ k, k < N → ∀ B, Inv k B → B.v i = k → B.v vONE = 1 →
      wp K body (fun B' => Inv (k + 1) B' ∧ B'.v i = B.v i ∧ B'.v c = B.v c ∧
        B'.v vONE = B.v vONE) B) :
    IRuns K (hfor i c lim vONE body) A (N * (wcost body + 7) + 10) (Inv N) :=
  ifor_runs_le i c lim vONE hic hli hlc body N (wcost body) Inv A hN hone hoi hoc hK hInv h0
    (fun k hk B hB hi hc ho => (wp_ok body _ B (hstep k hk B hB hi ho)).mono le_rfl
      (fun B' h => ⟨h.1, h.2.1.trans hi, h.2.2.1.trans hc, h.2.2.2.trans ho⟩))

theorem fn_VOnly_refl (ws : List (Fin NV)) (A : ISt) : VOnly ws A A := ⟨rfl, rfl, fun _ _ => rfl⟩

theorem fn_VOnly_setv {ws : List (Fin NV)} {A B : ISt} (h : VOnly ws A B) (x : Fin NV) (hx : x ∈ ws)
    (w : ℤ) : VOnly ws A (B.setv x w) :=
  ⟨h.1, h.2.1, fun z hz => by
    simp only [ISt.setv_v]; rw [if_neg (fun e : z = x => hz (e ▸ hx))]; exact h.2.2 z hz⟩

theorem fn_VOnly_v {ws : List (Fin NV)} {A B : ISt} (h : VOnly ws A B) (z : Fin NV) (hz : z ∉ ws) :
    B.v z = A.v z := h.2.2 z hz

theorem fn_Fr_of_VOnly {ws vs : List (Fin NV)} {as : List (Fin NA)} {A B : ISt} (h : VOnly ws A B)
    (hws : ∀ x ∈ ws, x ∈ vs) : Fr vs as A B :=
  ⟨fun x hx => h.2.2 x (fun h' => hx (hws x h')), fun t _ => by rw [h.1], h.2.1⟩

theorem fn_VOnly_trans {ws : List (Fin NV)} {A B C : ISt} (h1 : VOnly ws A B) (h2 : VOnly ws B C) :
    VOnly ws A C :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun z hz => (h2.2.2 z hz).trans (h1.2.2 z hz)⟩

theorem fn_wp_mid {K : ℕ} (a b : HS) (P Q : ISt → Prop) (S : ISt) (h1 : wp K a P S)
    (h2 : ∀ B, P B → wp K b Q B) : wp K (.seq a b) Q S := wp_mono a P _ S h2 h1

def fn_P1 : HS := hfor fI fC vN vONE (seqs [.setc fT 0, .aset aCard fI fT])

theorem fn_P1_runs {K : ℕ} (n R : ℕ) (B : ISt) (hn : B.v vN = n) (hone : B.v vONE = 1)
    (hK : Room K R) (hnR : n ≤ R) :
    IRuns K fn_P1 B (n * 100 + 10)
      (fun B' => Fr (scratchV 40) [aCard] B B' ∧ ∀ v < n, B'.a aCard v = 0) := by
  refine (fn_for fI fC vN (by decide) (by decide) (by decide) (by decide) (by decide) _ n
    (fun k B' => Fr (scratchV 40) [aCard] B B' ∧ ∀ v < k, B'.a aCard v = 0) B hn hone
    (by unfold Room at hK; omega) (fun k B' w h => ⟨⟨fn_Fr_setv h.1 _ (by decide) w, h.2⟩,
      ⟨fn_Fr_setv h.1 _ (by decide) w, h.2⟩⟩) ⟨fn_Fr_refl _ _ _, fun v hv => by omega⟩ ?_).mono
    (by have : wcost (seqs [.setc fT 0, .aset aCard fI fT]) ≤ 93 := by decide
        nlinarith) (fun B' h => ⟨h.1, h.2⟩)
  intro k hk B1 hB hi ho
  simp only [seqs, wp, ISt.setv_v, ISt.seta_v, ISt.setv_a]
  simp only [fT, fI, fC, vONE, if_true, Fin.reduceEq, if_false] at hi ⊢
  refine ⟨by simp, fn_win hK (by rw [hi]; omega) (by rw [hi]; push_cast; omega),
    ⟨fn_Fr_seta (fn_Fr_setv hB.1 _ (by decide) _) _ (by simp) _ _, fun v hv => ?_⟩, by simp, by simp,
    by simp⟩
  simp only [ISt.seta_a, ISt.setv_a, true_and, hi]
  split_ifs with h
  · rfl
  · exact hB.2 v (by omega)

theorem fn_card_succ (k : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range (k + 1)).filter P).card = ((Finset.range k).filter P).card + if P k then 1 else 0 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

def fn_P2 : HS := hfor fI fC vN vONE (seqs [.aget fT aPO fI,
  fn_ifEq fT fI fD (seqs [.aget fY aPart fI, .aget fW aCard fY, .add fW fW vONE, .aset aCard fY fW])
    .skip])

open Classical in
theorem fn_P2_runs {K : ℕ} (n R : ℕ) (p p' : ℕ → ℕ) (B : ISt) (hn : B.v vN = n) (hone : B.v vONE = 1)
    (hK : Room K R) (hnR : n ≤ R) (hp' : RepMap n p') (hp : RepMap n p)
    (hPO : ∀ v < n, B.a aPO v = p v) (hPa : ∀ v < n, B.a aPart v = p' v)
    (h0 : ∀ v < n, B.a aCard v = 0) :
    IRuns K fn_P2 B (n * 400 + 10)
      (fun B' => Fr (scratchV 40) [aCard] B B' ∧ ∀ x < n,
        B'.a aCard x = ((Finset.range n).filter (fun y => p y = y ∧ p' y = x)).card) := by
  have hKn : n + 1 ≤ K := by unfold Room at hK; omega
  refine (fn_for fI fC vN (by decide) (by decide) (by decide) (by decide) (by decide) _ n
    (fun k B' => Fr (scratchV 40) [aCard] B B' ∧ ∀ x < n,
      B'.a aCard x = ((Finset.range k).filter (fun y => p y = y ∧ p' y = x)).card) B hn hone hKn
    (fun k B' w h => ⟨⟨fn_Fr_setv h.1 _ (by decide) w, h.2⟩, ⟨fn_Fr_setv h.1 _ (by decide) w, h.2⟩⟩)
    ⟨fn_Fr_refl _ _ _, fun v hv => by simp [h0 v hv]⟩ ?_).mono
    (by have : wcost (seqs [.aget fT aPO fI,
          fn_ifEq fT fI fD (seqs [.aget fY aPart fI, .aget fW aCard fY, .add fW fW vONE,
            .aset aCard fY fW]) .skip]) ≤ 393 := by decide
        nlinarith) (fun B' h => h)
  intro k hk B1 hB hi ho
  have hPOk : B1.a aPO k = p k := by rw [hB.1.2.1 aPO (by decide)]; exact hPO k hk
  have hPak : B1.a aPart k = p' k := by rw [hB.1.2.1 aPart (by decide)]; exact hPa k hk
  have hcnt := hB.2
  have hFr := hB.1
  simp only [seqs, wp]
  refine ⟨fn_win hK (by rw [hi]; omega) (by rw [hi]; push_cast; omega), ?_⟩
  apply fn_wp_ifEq _ _ _ (by decide) (by decide)
  · simp only [ISt.setv_v, fT, fI, if_true, Fin.reduceEq, if_false] at hi ⊢
    rw [hi, Int.toNat_natCast, hPOk]
    exact fn_abs hK (by rw [abs_le]; have := (hp k hk).1; constructor <;> push_cast <;> omega)
  · intro heq w
    simp only [ISt.setv_v, fT, fI, if_true, Fin.reduceEq, if_false] at heq hi
    rw [hi, Int.toNat_natCast, hPOk] at heq
    have hpk : p k = k := by exact_mod_cast heq
    have hq := hp' k hk
    simp only [seqs, wp, ISt.setv_v, ISt.seta_v, fT, fI, fY, fW, fC, fD, vONE, if_true, Fin.reduceEq,
      if_false, hi, Int.toNat_natCast, hPak, ISt.setv_a]
    refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, by simp, by simp, by simp⟩
    · exact fn_win hK (by omega) (by push_cast; omega)
    · exact fn_win hK (by omega) (by push_cast; omega)
    · have ho' : B1.v 48 = 1 := ho
      rw [hcnt _ hq.1, ho']
      have := Finset.card_le_card (Finset.filter_subset (fun y => p y = y ∧ p' y = p' k) (Finset.range k))
      rw [Finset.card_range] at this
      exact fn_abs hK (by rw [abs_le]; constructor <;> push_cast <;> omega)
    · exact fn_win hK (by omega) (by push_cast; omega)
    · apply fn_Fr_seta _ _ (by decide)
      apply fn_Fr_setv _ _ (by decide)
      apply fn_Fr_setv _ _ (by decide)
      apply fn_Fr_setv _ _ (by decide)
      apply fn_Fr_setv _ _ (by decide)
      apply fn_Fr_setv _ _ (by decide)
      exact hFr
    · intro x hx
      have ho' : B1.v 48 = 1 := ho
      simp only [ISt.seta_a, ISt.setv_a, true_and, Int.toNat_natCast, ho']
      rw [fn_card_succ]
      by_cases hx' : x = p' k
      · subst hx'; simp [hpk, hcnt _ hq.1]
      · rw [if_neg hx', hcnt x hx]; simp [Ne.symm hx']
  · intro hne w
    simp only [ISt.setv_v, fT, fI, if_true, Fin.reduceEq, if_false] at hne hi
    rw [hi, Int.toNat_natCast, hPOk] at hne
    have hpk : p k ≠ k := fun e => hne (by rw [e])
    simp only [wp, ISt.setv_v, fT, fI, fD, fC, vONE, if_true, Fin.reduceEq, if_false, ISt.setv_a]
    refine ⟨⟨fn_Fr_setv (fn_Fr_setv hFr _ (by decide) _) _ (by decide) _, fun x hx => ?_⟩, by simp, by simp,
      by simp⟩
    rw [fn_card_succ, hcnt x hx]; simp [hpk]

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def fn_ws3 : List (Fin NV) := [fZ, fG, fT, fD, fW, fX, fY]

def fn_M (ws : List (Fin NV)) (B1 : ISt) (vals : List (Fin NV × ℤ)) (B : ISt) : Prop :=
  VOnly ws B1 B ∧ ∀ e ∈ vals, B.v e.1 = e.2

def fn_b3 : HS := seqs [.setc fZ 0, .setc fG 0, .aget fT aPO fI,
  fn_ifEq fT fI fD (.setc fG 1) .skip,
  .aget fT aPart fI, fn_ifEq fT fI fD .skip (.setc fG 0),
  .setc fW 0, fn_ifEq fG vONE fD (seqs [.aget fT aFlag fI, fn_ifEq fT fZ fD (.setc fW 1) .skip]) .skip,
  .setc fX 0, .setc fY 0,
  fn_ifEq fW vONE fD (seqs [.aget fT aCard fI, fn_ifEq fT vONE fD (.setc fX 1) (.setc fY 1)]) .skip,
  .aset aX1 fI fX, .aset aX2 fI fY]

def fn_P3 : HS := hfor fI fC vN vONE fn_b3

def fn_D1 (p p' : ℕ → ℕ) (fl cn : ℕ → ℤ) (x : ℕ) : Prop :=
  p x = x ∧ p' x = x ∧ fl x = 0 ∧ cn x = 1

def fn_D2 (p p' : ℕ → ℕ) (fl cn : ℕ → ℤ) (x : ℕ) : Prop :=
  p x = x ∧ p' x = x ∧ fl x = 0 ∧ cn x ≠ 1

open Classical in
def fn_I3 (B : ISt) (p p' : ℕ → ℕ) (k : ℕ) (B' : ISt) : Prop :=
  Fr (scratchV 40) [aX1, aX2] B B' ∧ ∀ x < k,
    B'.a aX1 x = (if fn_D1 p p' (B.a aFlag) (B.a aCard) x then 1 else 0) ∧
    B'.a aX2 x = (if fn_D2 p p' (B.a aFlag) (B.a aCard) x then 1 else 0)

set_option maxHeartbeats 1000000 in
open Classical in
theorem fn_P3_runs {K : ℕ} (n R : ℕ) (p p' : ℕ → ℕ) (B : ISt) (hn : B.v vN = n)
    (hone : B.v vONE = 1) (hK : Room K R) (hnR : n ≤ R) (hp' : RepMap n p') (hp : RepMap n p)
    (hPO : ∀ v < n, B.a aPO v = p v) (hPa : ∀ v < n, B.a aPart v = p' v)
    (hCa : ∀ v < n, 0 ≤ B.a aCard v ∧ B.a aCard v ≤ n)
    (hFl : ∀ v < n, p' v = v → 0 ≤ B.a aFlag v ∧ B.a aFlag v ≤ 1) :
    IRuns K fn_P3 B (n * 1000 + 10) (fn_I3 B p p' n) := by
  have hKn : n + 1 ≤ K := by unfold Room at hK; omega
  refine (fn_for fI fC vN (by decide) (by decide) (by decide) (by decide) (by decide) _ n
    (fn_I3 B p p') B hn hone hKn
    (fun k B' w h => ⟨⟨fn_Fr_setv h.1 _ (by decide) w, h.2⟩, ⟨fn_Fr_setv h.1 _ (by decide) w, h.2⟩⟩)
    ⟨fn_Fr_refl _ _ _, fun v hv => by omega⟩ ?_).mono
    (by have : wcost fn_b3 ≤ 993 := by decide
        nlinarith) (fun B' h => h)
  intro k hk B1 hB hi ho
  have hFr := hB.1
  have ePOk : B1.a aPO k = p k := by rw [hFr.2.1 aPO (by decide)]; exact hPO k hk
  have ePak : B1.a aPart k = p' k := by rw [hFr.2.1 aPart (by decide)]; exact hPa k hk
  have eFl : B1.a aFlag = B.a aFlag := hFr.2.1 aFlag (by decide)
  have eCa : B1.a aCard = B.a aCard := hFr.2.1 aCard (by decide)
  have wk : IWin K (k : ℤ) := fn_win hK (by omega) (by push_cast; omega)
  have hpk := hp k hk
  have hp'k := hp' k hk
  have bnd : ∀ a b : ℤ, 0 ≤ a → a ≤ n → 0 ≤ b → b ≤ n → |a - b| ≤ (K : ℤ) := fun a b h1 h2 h3 h4 =>
    fn_abs hK (by rw [abs_le]; constructor <;> push_cast <;> omega)
  have c1 : |(1 : ℤ)| ≤ (K : ℤ) := by simp; omega
  have c0 : |(0 : ℤ)| ≤ (K : ℤ) := by simp
  have ws3 : fn_ws3 = [26, 34, 22, 25, 24, 37, 23] := rfl
  simp only [fn_b3, seqs, fZ, fG, fT, fI, fD, fW, fX, fY, fC, vONE, aPO, aPart, aFlag, aCard, aX1,
    aX2] at hi ho ePOk ePak eFl eCa ⊢
  simp only [wp, ISt.setv_v, ISt.seta_v, ISt.setv_a, ISt.seta_a, Fin.reduceEq, if_true, if_false,
    false_and, true_and, Int.toNat_natCast, hi]
  refine ⟨c0, c0, wk, ?_⟩

  refine wp_mono _ (fn_M fn_ws3 B1 [(26, 0), (34, if p k = k then 1 else 0)]) _ _
    (fun B2 hB2 => ?_) ?_
  rotate_left
  · apply fn_wp_ifEq _ _ _ (by decide) (by decide)
    · simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false, hi, ePOk]
      exact bnd _ _ (by omega) (by omega) (by omega) (by omega)
    · intro h w
      simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false, hi, ePOk] at h
      have h' : p k = k := by exact_mod_cast h
      simp only [wp]
      refine ⟨c1, ?_, ?_⟩
      · rw [ws3]
        repeat (first | apply fn_VOnly_setv _ _ (by decide))
        exact fn_VOnly_refl _ _
      · simp [h']
    · intro h w
      simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false, hi, ePOk] at h
      have h' : p k ≠ k := fun e => h (by rw [e])
      simp only [wp]
      refine ⟨?_, ?_⟩
      · rw [ws3]
        repeat (first | apply fn_VOnly_setv _ _ (by decide))
        exact fn_VOnly_refl _ _
      · simp [h']

  have e20 : B2.v 20 = k := (fn_VOnly_v hB2.1 20 (by rw [ws3]; decide)).trans hi
  have e48 : B2.v 48 = 1 := (fn_VOnly_v hB2.1 48 (by rw [ws3]; decide)).trans ho
  have ea2 : B2.a = B1.a := hB2.1.1
  have hv2 := hB2.2
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hv2
  simp only [wp, ISt.setv_v, ISt.seta_v, ISt.setv_a, ISt.seta_a, Fin.reduceEq, if_true, if_false,
    false_and, true_and, Int.toNat_natCast, e20, ea2]
  refine ⟨wk, ?_⟩
  refine wp_mono _ (fn_M fn_ws3 B1 [(26, 0), (34, if p k = k ∧ p' k = k then 1 else 0)]) _ _
    (fun B3 hB3 => ?_) ?_
  rotate_left
  · apply fn_wp_ifEq _ _ _ (by decide) (by decide)
    · simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false, e20, ePak]
      exact bnd _ _ (by omega) (by omega) (by omega) (by omega)
    · intro h w
      simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false, e20, ePak] at h
      have h' : p' k = k := by exact_mod_cast h
      simp only [wp]
      refine ⟨?_, ?_⟩
      · apply fn_VOnly_trans hB2.1; rw [ws3]
        repeat (first | apply fn_VOnly_setv _ _ (by decide))
        exact fn_VOnly_refl _ _
      · simp [h', hv2.1, hv2.2]
    · intro h w
      simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false, e20, ePak] at h
      have h' : p' k ≠ k := fun e => h (by rw [e])
      simp only [wp]
      refine ⟨c0, ?_, ?_⟩
      · apply fn_VOnly_trans hB2.1; rw [ws3]
        repeat (first | apply fn_VOnly_setv _ _ (by decide))
        exact fn_VOnly_refl _ _
      · simp [h', hv2.1]

  have e20' : B3.v 20 = k := (fn_VOnly_v hB3.1 20 (by rw [ws3]; decide)).trans hi
  have e48' : B3.v 48 = 1 := (fn_VOnly_v hB3.1 48 (by rw [ws3]; decide)).trans ho
  have ea3 : B3.a = B1.a := hB3.1.1
  have hv3 := hB3.2
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hv3
  try simp only [wp, ISt.setv_v, ISt.seta_v, ISt.setv_a, ISt.seta_a, Fin.reduceEq, if_true, if_false,
    false_and, true_and, Int.toNat_natCast, e20', e48', ea3]
  refine ⟨c0, ?_⟩
  refine wp_mono _ (fn_M fn_ws3 B1 [(26, 0),
    (24, if p k = k ∧ p' k = k ∧ B.a aFlag k = 0 then 1 else 0)]) _ _ (fun B4 hB4 => ?_) ?_
  rotate_left
  · apply fn_wp_ifEq _ _ _ (by decide) (by decide)
    · simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false, e48', hv3.2]
      split_ifs <;> simp <;> omega
    · intro h w
      simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false, e48', hv3.2] at h
      have hG : p k = k ∧ p' k = k := by by_contra hc; rw [if_neg hc] at h; omega
      have hfl := hFl k hk hG.2
      simp only [aFlag] at hfl
      simp only [wp, ISt.setv_v, ISt.seta_v, ISt.setv_a, ISt.seta_a, Fin.reduceEq, if_true, if_false,
        false_and, true_and, Int.toNat_natCast, e20', e48', ea3, eFl]
      refine ⟨wk, ?_⟩
      apply fn_wp_ifEq _ _ _ (by decide) (by decide)
      · simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false, hv3.1, eFl]
        exact fn_abs hK (by rw [abs_le]; constructor <;> push_cast <;> omega)
      · intro h2 w2
        simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false, hv3.1, eFl] at h2
        simp only [wp]
        refine ⟨c1, ?_, ?_⟩
        · apply fn_VOnly_trans hB3.1; rw [ws3]
          repeat (first | apply fn_VOnly_setv _ _ (by decide))
          exact fn_VOnly_refl _ _
        · simp only [aFlag] at h2 ⊢; simp [hG.1, hG.2, h2, hv3.1]
      · intro h2 w2
        simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false, hv3.1, eFl] at h2
        simp only [wp]
        refine ⟨?_, ?_⟩
        · apply fn_VOnly_trans hB3.1; rw [ws3]
          repeat (first | apply fn_VOnly_setv _ _ (by decide))
          exact fn_VOnly_refl _ _
        · simp only [aFlag] at h2 ⊢; simp [h2, hv3.1]
    · intro h w
      simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false, e48', hv3.2] at h
      have hG : ¬ (p k = k ∧ p' k = k) := by intro hc; rw [if_pos hc] at h; omega
      simp only [wp]
      refine ⟨?_, ?_⟩
      · apply fn_VOnly_trans hB3.1; rw [ws3]
        repeat (first | apply fn_VOnly_setv _ _ (by decide))
        exact fn_VOnly_refl _ _
      · have : ¬ (p k = k ∧ p' k = k ∧ B.a aFlag k = 0) := fun hc => hG ⟨hc.1, hc.2.1⟩
        simp [ISt.setv_v, if_neg this, hv3.1]

  have e20'' : B4.v 20 = k := (fn_VOnly_v hB4.1 20 (by rw [ws3]; decide)).trans hi
  have e48'' : B4.v 48 = 1 := (fn_VOnly_v hB4.1 48 (by rw [ws3]; decide)).trans ho
  have ea4 : B4.a = B1.a := hB4.1.1
  have hv4 := hB4.2
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hv4
  try simp only [wp, ISt.setv_v, ISt.seta_v, ISt.setv_a, ISt.seta_a, Fin.reduceEq, if_true, if_false,
    false_and, true_and, Int.toNat_natCast, e20'', e48'', ea4]
  refine ⟨c0, c0, ?_⟩
  refine wp_mono _ (fn_M fn_ws3 B1 [(37, if fn_D1 p p' (B.a aFlag) (B.a aCard) k then 1 else 0),
    (23, if fn_D2 p p' (B.a aFlag) (B.a aCard) k then 1 else 0)]) _ _ (fun B5 hB5 => ?_) ?_
  rotate_left
  · apply fn_wp_ifEq _ _ _ (by decide) (by decide)
    · simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false, e48'', hv4.2]
      split_ifs <;> simp <;> omega
    · intro h w
      simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false, e48'', hv4.2] at h
      have hW : p k = k ∧ p' k = k ∧ B.a aFlag k = 0 := by by_contra hc; rw [if_neg hc] at h; omega
      have hca := hCa k hk
      simp only [aCard] at hca
      simp only [wp, ISt.setv_v, ISt.seta_v, ISt.setv_a, ISt.seta_a, Fin.reduceEq, if_true, if_false,
        false_and, true_and, Int.toNat_natCast, e20'', e48'', ea4, eCa]
      refine ⟨wk, ?_⟩
      apply fn_wp_ifEq _ _ _ (by decide) (by decide)
      · simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false, e48'']
        exact fn_abs hK (by rw [abs_le]; constructor <;> push_cast <;> omega)
      · intro h2 w2
        simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false, e48''] at h2
        simp only [wp]
        refine ⟨c1, ?_, ?_⟩
        · apply fn_VOnly_trans hB4.1; rw [ws3]
          repeat (first | apply fn_VOnly_setv _ _ (by decide))
          exact fn_VOnly_refl _ _
        · have d1 : fn_D1 p p' (B.a aFlag) (B.a aCard) k := ⟨hW.1, hW.2.1, hW.2.2, by simpa [aCard] using h2⟩
          have d2 : ¬ fn_D2 p p' (B.a aFlag) (B.a aCard) k := fun hc => hc.2.2.2 (by simpa [aCard] using h2)
          simp [ISt.setv_v, if_pos d1, if_neg d2]
      · intro h2 w2
        simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false, e48''] at h2
        simp only [wp]
        refine ⟨c1, ?_, ?_⟩
        · apply fn_VOnly_trans hB4.1; rw [ws3]
          repeat (first | apply fn_VOnly_setv _ _ (by decide))
          exact fn_VOnly_refl _ _
        · have d1 : ¬ fn_D1 p p' (B.a aFlag) (B.a aCard) k := fun hc => h2 (by simpa [aCard] using hc.2.2.2)
          have d2 : fn_D2 p p' (B.a aFlag) (B.a aCard) k := ⟨hW.1, hW.2.1, hW.2.2, fun hc => h2 (by simpa [aCard] using hc)⟩
          simp [ISt.setv_v, if_pos d2, if_neg d1]
    · intro h w
      simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false, e48'', hv4.2] at h
      have hW : ¬ (p k = k ∧ p' k = k ∧ B.a aFlag k = 0) := by intro hc; rw [if_pos hc] at h; omega
      have d1 : ¬ fn_D1 p p' (B.a aFlag) (B.a aCard) k := fun hc => hW ⟨hc.1, hc.2.1, hc.2.2.1⟩
      have d2 : ¬ fn_D2 p p' (B.a aFlag) (B.a aCard) k := fun hc => hW ⟨hc.1, hc.2.1, hc.2.2.1⟩
      simp only [wp]
      refine ⟨?_, ?_⟩
      · apply fn_VOnly_trans hB4.1; rw [ws3]
        repeat (first | apply fn_VOnly_setv _ _ (by decide))
        exact fn_VOnly_refl _ _
      · simp [ISt.setv_v, if_neg d1, if_neg d2]

  have e5 : B5.v 20 = k := (fn_VOnly_v hB5.1 20 (by rw [ws3]; decide)).trans hi
  have hv5 := hB5.2
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hv5
  rw [e5, Int.toNat_natCast, hv5.1, hv5.2]
  refine ⟨wk, wk, ⟨?_, fun x hx => ?_⟩, rfl, fn_VOnly_v hB5.1 21 (by rw [ws3]; decide),
    fn_VOnly_v hB5.1 48 (by rw [ws3]; decide)⟩
  · apply fn_Fr_trans hFr
    apply fn_Fr_seta _ _ (by decide)
    apply fn_Fr_seta _ _ (by decide)
    exact fn_Fr_of_VOnly hB5.1 (by rw [ws3]; decide)
  · have ea5 : B5.a = B1.a := hB5.1.1
    simp only [ISt.seta_a, aX1, aX2, Fin.reduceEq, false_and, if_false, true_and]
    by_cases hxk : x = k
    · subst hxk; simp
    · rw [if_neg hxk, if_neg hxk, ea5]
      have := hB.2 x (by omega)
      simp only [aX1, aX2] at this
      exact this

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def fn_P3r : HS := seqs [.setc fZ 0, .aget fT aPO vR, .aset aX1 fT fZ, .aget fT aPart vR, .aset aX2 fT fZ]

theorem fn_P3r_runs {K : ℕ} (n R r : ℕ) (p p' : ℕ → ℕ) (B : ISt) (hK : Room K R) (hnR : n ≤ R)
    (hp' : RepMap n p') (hp : RepMap n p) (hr : B.v vR = r) (hrn : r < n)
    (hPO : ∀ v < n, B.a aPO v = p v) (hPa : ∀ v < n, B.a aPart v = p' v) (f1 f2 : ℕ → Prop)
    [DecidablePred f1] [DecidablePred f2]
    (h1 : ∀ x < n, B.a aX1 x = if f1 x then 1 else 0) (h2 : ∀ x < n, B.a aX2 x = if f2 x then 1 else 0) :
    IRuns K fn_P3r B 200 (fun B' => Fr (scratchV 40) [aX1, aX2] B B' ∧
      (∀ x < n, B'.a aX1 x = if f1 x ∧ p r ≠ x then 1 else 0) ∧
      (∀ x < n, B'.a aX2 x = if f2 x ∧ p' r ≠ x then 1 else 0)) := by
  have hpr := (hp r hrn).1
  have hp'r := (hp' r hrn).1
  refine (wp_ok _ _ B ?_).mono (by decide) (fun B' h => h)
  have ePOr := hPO r hrn
  have ePar := hPa r hrn
  simp only [fn_P3r, seqs, wp, fZ, fT, vR, aX1, aX2, aPO, aPart, ISt.setv_v, ISt.seta_v, ISt.setv_a,
    ISt.seta_a, Fin.reduceEq, if_true, if_false, false_and, true_and, Int.toNat_natCast] at hr ePOr ePar h1 h2 ⊢
  rw [hr, Int.toNat_natCast, ePOr, Int.toNat_natCast, ePar, Int.toNat_natCast]
  refine ⟨by simp, fn_win hK (by omega) (by push_cast; omega), fn_win hK (by omega) (by push_cast; omega),
    fn_win hK (by omega) (by push_cast; omega), fn_win hK (by omega) (by push_cast; omega), ?_, ?_, ?_⟩
  · repeat (first | apply fn_Fr_seta _ _ (by decide) | apply fn_Fr_setv _ _ (by decide))
    exact fn_Fr_refl _ _ _
  · intro x hx
    by_cases e : x = p r
    · simp [e]
    · have : p r ≠ x := fun h => e h.symm
      simp only [if_neg e, h1 x hx, this, ne_eq, not_false_eq_true, and_true]
  · intro x hx
    by_cases e : x = p' r
    · simp [e]
    · have : p' r ≠ x := fun h => e h.symm
      simp only [if_neg e, h2 x hx, this, ne_eq, not_false_eq_true, and_true]

def fn_b4 : HS := seqs [.aget fT aC fI, .add fS fS fT]

def fn_P4 : HS := seqs [.setc fS 0, hfor fI fC vM vONE fn_b4, .add fS1 fS vONE]

theorem fn_P4_runs {K : ℕ} (m R : ℕ) (Cp : ℕ → ℕ) (B : ISt) (hm : B.v vM = m) (hone : B.v vONE = 1)
    (hK : Room K R) (hmR : m ≤ R) (hC : ∀ j < m, B.a aC j = Cp j)
    (hS : ∑ j ∈ Finset.range m, Cp j + 1 ≤ K) :
    IRuns K fn_P4 B (m * 100 + 100) (fun B' => Fr (scratchV 40) [] B B' ∧
      B'.v fS = ∑ j ∈ Finset.range m, Cp j ∧ B'.v fS1 = ∑ j ∈ Finset.range m, Cp j + 1) := by
  have hKm : m + 1 ≤ K := by unfold Room at hK; omega
  have c0 : |(0 : ℤ)| ≤ (K : ℤ) := by simp
  have hle : ∀ k ≤ m, ∑ j ∈ Finset.range k, Cp j ≤ ∑ j ∈ Finset.range m, Cp j := fun k hk =>
    Finset.sum_le_sum_of_subset (Finset.range_mono hk)
  unfold fn_P4
  refine (IRuns.seqs_cons (c1 := cC 0) (c2 := m * (wcost fn_b4 + 7) + 10 + (1 + 0)) (P1 := (· = B.setv fS 0)) (IRuns.setc _ _ _ c0) ?_).mono
    (c' := m * 100 + 100) ?_ (fun _ h => h)
  swap
  · have : wcost fn_b4 ≤ 31 := by decide
    have : cC 0 = 2 := cC_0
    nlinarith
  intro B1 e; subst e
  refine IRuns.seqs_cons (c1 := m * (wcost fn_b4 + 7) + 10) (P1 := fun B2 => Fr (scratchV 40) [] B B2 ∧
    B2.v fS = ∑ j ∈ Finset.range m, Cp j) ?_ ?_
  · refine fn_for fI fC vM (by decide) (by decide) (by decide) (by decide) (by decide) _ m
      (fun k B' => Fr (scratchV 40) [] B B' ∧ B'.v fS = ∑ j ∈ Finset.range k, Cp j) _
      (by simp [fS, vM, fI]; exact hm) (by simp [fS, vONE]; exact hone) hKm
      (fun k B' w h => ⟨⟨fn_Fr_setv h.1 _ (by decide) w, by
          simp only [ISt.setv_v, fI, fS, Fin.reduceEq, if_false]; exact h.2⟩,
        ⟨fn_Fr_setv h.1 _ (by decide) w, by simp only [ISt.setv_v, fC, fS, Fin.reduceEq, if_false]; exact h.2⟩⟩)
      ⟨fn_Fr_setv (fn_Fr_refl _ _ _) _ (by decide) _, by simp⟩ ?_
    intro k hk B2 hB hi ho
    have eC : B2.a aC k = Cp k := by rw [hB.1.2.1 aC (by simp)]; exact hC k hk
    simp only [fn_b4, seqs, wp, fT, fI, fS, fC, vONE, ISt.setv_v, ISt.setv_a, Fin.reduceEq, if_true,
      if_false] at hi hB eC ⊢
    rw [hi, Int.toNat_natCast, eC, hB.2]
    have := hle (k + 1) (by omega)
    rw [Finset.sum_range_succ] at this
    refine ⟨fn_win hK (by omega) (by push_cast; omega), fn_absN (R := ∑ j ∈ Finset.range m, Cp j)
      (by omega) (by positivity) (by exact_mod_cast this), ⟨?_, ?_⟩, by simp, by simp, by simp⟩
    · repeat (first | apply fn_Fr_setv _ _ (by decide))
      exact hB.1
    · rw [Finset.sum_range_succ, Nat.cast_add]
  intro B2 hB2
  refine IRuns.seqs_cons (c1 := 1) (c2 := 0) (P1 := fun B3 => Fr (scratchV 40) [] B B3 ∧
      B3.v fS = ∑ j ∈ Finset.range m, Cp j ∧ B3.v fS1 = ∑ j ∈ Finset.range m, Cp j + 1)
    ((IRuns.add fS1 fS vONE B2 ?_).mono le_rfl ?_) (fun B3 h => (IRuns.seqs_nil _).mono le_rfl
      (fun _ e => e ▸ h))
  · rw [hB2.2, (hB2.1.1 vONE (by decide)).trans hone]
    exact fn_absN (R := ∑ j ∈ Finset.range m, Cp j + 1) (by omega) (by positivity) (by push_cast; rfl)
  · intro B3 e; subst e
    refine ⟨fn_Fr_setv hB2.1 _ (by decide) _, ?_, ?_⟩
    · simp only [ISt.setv_v, fS1, fS, Fin.reduceEq, if_false]; exact hB2.2
    · simp only [ISt.setv_v, if_true, hB2.2, (hB2.1.1 vONE (by decide)).trans hone]

def fn_b5 : HS := seqs [.aget fY aRC fI, .aget fT aX1 fY, fn_ifEq fT fZ fD .skip
  (seqs [.aget fW aRW fI, .sub fW fS fW, .mul fT fY fS1, .add fT fT fW, .aset aEF fN fT,
    .aset aET fN fI, .add fN fN vONE])]

def fn_P5 : HS := seqs [.setc fN 0, .setc fZ 0, hfor fI fC vNR vONE fn_b5]

def fn_sel (rc : ℕ → ℕ) (Uf : ℕ → Prop) [DecidablePred Uf] (k : ℕ) : List ℕ :=
  (List.range k).filter (fun i => Uf (rc i))

def fn_key (rc rw : ℕ → ℕ) (S i : ℕ) : ℕ := rc i * (S + 1) + (S - rw i)

theorem fn_sel_succ (rc : ℕ → ℕ) (Uf : ℕ → Prop) [DecidablePred Uf] (k : ℕ) :
    fn_sel rc Uf (k + 1) = fn_sel rc Uf k ++ if Uf (rc k) then [k] else [] := by
  unfold fn_sel; rw [List.range_succ, List.filter_append]
  split_ifs with h <;> simp [h]

theorem fn_sel_length_le (rc : ℕ → ℕ) (Uf : ℕ → Prop) [DecidablePred Uf] (k : ℕ) :
    (fn_sel rc Uf k).length ≤ k := by
  have := List.length_filter_le (fun i => decide (Uf (rc i))) (List.range k)
  simpa [fn_sel] using this

def fn_I5 (B : ISt) (rc rw : ℕ → ℕ) (Uf : ℕ → Prop) [DecidablePred Uf] (S k : ℕ) (B' : ISt) : Prop :=
  Fr (scratchV 40) [aEF, aET] B B' ∧ B'.v fZ = 0 ∧ B'.v fS = S ∧ B'.v fS1 = S + 1 ∧
    B'.v fN = (fn_sel rc Uf k).length ∧ ∀ j < (fn_sel rc Uf k).length,
      B'.a aET j = (fn_sel rc Uf k).getD j 0 ∧ B'.a aEF j = fn_key rc rw S ((fn_sel rc Uf k).getD j 0)

set_option maxHeartbeats 1000000 in
theorem fn_P5_runs {K : ℕ} (n NR R S : ℕ) (rc rw : ℕ → ℕ) (Uf : ℕ → Prop) [DecidablePred Uf]
    (B : ISt) (hNR : B.v vNR = NR) (hone : B.v vONE = 1)
    (hK : Room K R) (hnR : n ≤ R) (hNRR : NR ≤ R) (hKS : (n + 1) * (S + 1) ≤ K)
    (hRC : ∀ i < NR, B.a aRC i = rc i ∧ rc i < n) (hRW : ∀ i < NR, B.a aRW i = rw i ∧ rw i ≤ S)
    (hX1 : ∀ c < n, B.a aX1 c = if Uf c then 1 else 0) (hS : B.v fS = S) (hS1 : B.v fS1 = S + 1) :
    IRuns K fn_P5 B (NR * 500 + 100) (fn_I5 B rc rw Uf S NR) := by
  have hKN : NR + 1 ≤ K := by unfold Room at hK; omega
  have c0 : |(0 : ℤ)| ≤ (K : ℤ) := by simp
  unfold fn_P5
  refine (IRuns.seqs_cons (c1 := cC 0) (c2 := cC 0 + (NR * (wcost fn_b5 + 7) + 10 + 0))
    (P1 := (· = B.setv fN 0)) (IRuns.setc _ _ _ c0) ?_).mono (c' := NR * 500 + 100) ?_ (fun _ h => h)
  swap
  · have : wcost fn_b5 ≤ 480 := by decide
    have : cC 0 = 2 := cC_0
    nlinarith
  intro B1 e; subst e
  refine IRuns.seqs_cons (c1 := cC 0) (c2 := NR * (wcost fn_b5 + 7) + 10 + 0)
    (P1 := (· = (B.setv fN 0).setv fZ 0)) (IRuns.setc _ _ _ c0) ?_
  intro B2 e; subst e
  refine IRuns.seqs_cons (c2 := 0) (P1 := fn_I5 B rc rw Uf S NR) ?_
    (fun B3 h => (IRuns.seqs_nil _).mono le_rfl (fun _ e => e ▸ h))
  refine fn_for fI fC vNR (by decide) (by decide) (by decide) (by decide) (by decide) _ NR
    (fn_I5 B rc rw Uf S) _ (by simp only [ISt.setv_v, fN, fZ, vNR, Fin.reduceEq, if_false]; exact hNR)
    (by simp only [ISt.setv_v, fN, fZ, vONE, Fin.reduceEq, if_false]; exact hone) hKN
    (fun k B' w h => ⟨?_, ?_⟩) ?_ ?_
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    refine ⟨fn_Fr_setv h1 _ (by decide) w, ?_, ?_, ?_, ?_, h6⟩ <;>
      simp only [ISt.setv_v, fI, fZ, fS, fS1, fN, Fin.reduceEq, if_false] <;> assumption
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    refine ⟨fn_Fr_setv h1 _ (by decide) w, ?_, ?_, ?_, ?_, h6⟩ <;>
      simp only [ISt.setv_v, fC, fZ, fS, fS1, fN, Fin.reduceEq, if_false] <;> assumption
  · refine ⟨?_, by simp [fZ], by simp only [ISt.setv_v, fS, fN, fZ, Fin.reduceEq, if_false]; exact hS,
      by simp only [ISt.setv_v, fS1, fN, fZ, Fin.reduceEq, if_false]; exact hS1,
      by simp [fN, fZ, fn_sel], by simp [fn_sel]⟩
    repeat (first | apply fn_Fr_setv _ _ (by decide))
    exact fn_Fr_refl _ _ _
  intro k hk B3 hB hi ho
  obtain ⟨hFr, hZ, hSv, hS1v, hN, hsel⟩ := hB
  obtain ⟨eRC, hrc⟩ := hRC k hk
  obtain ⟨eRW, hrw⟩ := hRW k hk
  have eRC' : B3.a aRC k = rc k := by rw [hFr.2.1 aRC (by decide)]; exact eRC
  have eRW' : B3.a aRW k = rw k := by rw [hFr.2.1 aRW (by decide)]; exact eRW
  have eX1 : B3.a aX1 (rc k) = if Uf (rc k) then 1 else 0 := by
    rw [hFr.2.1 aX1 (by decide)]; exact hX1 _ hrc
  have wk : IWin K (k : ℤ) := fn_win hK (by omega) (by push_cast; omega)
  have wc : IWin K (rc k : ℤ) := fn_win hK (by omega) (by push_cast; omega)
  have hlen := fn_sel_length_le rc Uf k
  have wN : IWin K ((fn_sel rc Uf k).length : ℤ) := fn_win hK (by omega) (by push_cast; omega)
  have c1 : |(1 : ℤ)| ≤ (K : ℤ) := by simp; omega
  simp only [fn_b5, seqs, fY, fT, fI, fC, fZ, fD, fW, fS, fS1, fN, vONE, aRC, aRW, aX1, aEF, aET]
    at hi ho eRC' eRW' eX1 hZ hSv hS1v hN hsel ⊢
  simp only [wp, ISt.setv_v, ISt.seta_v, ISt.setv_a, ISt.seta_a, Fin.reduceEq, if_true, if_false,
    false_and, true_and, Int.toNat_natCast, hi, eRC', eX1]
  refine ⟨wk, wc, ?_⟩
  apply fn_wp_ifEq _ _ _ (by decide) (by decide)
  · simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false, hZ]
    split_ifs <;> simp <;> omega
  · intro h w
    simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false, hZ] at h
    have hU : ¬ Uf (rc k) := by intro hc; rw [if_pos hc] at h; simp at h
    simp only [wp]
    have es := fn_sel_succ rc Uf k
    rw [if_neg hU, List.append_nil] at es
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · repeat (first | apply fn_Fr_setv _ _ (by decide))
      exact hFr
    all_goals simp only [ISt.setv_v, ISt.setv_a, Fin.reduceEq, if_false, es]
    all_goals try assumption
    all_goals try rfl
  · intro h w
    simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false, hZ] at h
    have hU : Uf (rc k) := by by_contra hc; rw [if_neg hc] at h; simp at h
    have es := fn_sel_succ rc Uf k
    rw [if_pos hU] at es
    have hkS : rc k * (S + 1) ≤ n * (S + 1) := Nat.mul_le_mul_right _ hrc.le
    have hnS : n * (S + 1) + (S + 1) ≤ K := by rw [Nat.add_mul] at hKS; omega
    simp only [wp, ISt.setv_v, ISt.seta_v, ISt.setv_a, ISt.seta_a, Fin.reduceEq, if_true, if_false,
      false_and, true_and, Int.toNat_natCast, hi, eRW', hSv, hS1v, hN, eRC']
    have hkS' : (rc k : ℤ) * (S + 1) ≤ n * (S + 1) := by exact_mod_cast hkS
    have hnS' : (n : ℤ) * (S + 1) + (S + 1) ≤ K := by exact_mod_cast hnS
    have hrw' : (rw k : ℤ) ≤ S := by exact_mod_cast hrw
    have h0 : (0 : ℤ) ≤ (rc k : ℤ) * (S + 1) := by positivity
    refine ⟨wk, ?_, ?_, ?_, wN, wN, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, trivial⟩
    · rw [abs_le]; constructor <;> omega
    · rw [abs_le]; constructor <;> omega
    · rw [abs_le]; constructor <;> omega
    · rw [ho]; rw [abs_le]; constructor <;> omega
    · repeat (first | apply fn_Fr_seta _ _ (by decide) | apply fn_Fr_setv _ _ (by decide))
      exact hFr
    · simp only [ISt.setv_v, ISt.seta_v, fZ, Fin.reduceEq, if_false]; exact hZ
    · simp only [ISt.setv_v, ISt.seta_v, fS, Fin.reduceEq, if_false]; exact hSv
    · simp only [ISt.setv_v, ISt.seta_v, fS1, Fin.reduceEq, if_false]; exact hS1v
    · simp only [ISt.setv_v, ISt.seta_v, fN, Fin.reduceEq, if_true, es, ho, List.length_append,
        List.length_singleton]; push_cast; ring
    · intro j hj
      rw [es, List.length_append, List.length_singleton] at hj
      rw [es]
      by_cases hjN : j < (fn_sel rc Uf k).length
      · have hne : j ≠ (fn_sel rc Uf k).length := by omega
        simp only [ISt.setv_a, ISt.seta_a, aEF, aET, Fin.reduceEq, false_and, if_false, true_and, hne]
        rw [List.getD_append _ _ _ _ hjN]; exact hsel j hjN
      · have hjN' : j = (fn_sel rc Uf k).length := by omega
        subst hjN'
        rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
        simp only [ISt.setv_a, ISt.seta_a, aEF, aET, Fin.reduceEq, false_and, if_false, true_and, if_true,
          List.getD_cons_zero]
        unfold fn_key; push_cast [hrw]; ring

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def fn_b7 : HS := seqs [.aget fT aEW fI, .aget fT aET fT, .aget fY aRU fT, .aset aRS fI fY,
  .aget fY aRC fT, .aset aRA fI fY]

def fn_P7 : HS := hfor fI fC fN vONE fn_b7

theorem fn_P7_runs {K : ℕ} (N NR R : ℕ) (sel : List ℕ) (σ ru rc : ℕ → ℕ) (B : ISt)
    (hN : B.v fN = N) (hone : B.v vONE = 1) (hK : Room K R) (hNR : N ≤ R) (hNRR : NR ≤ R)
    (hET : ∀ t < N, B.a aET t = sel.getD t 0 ∧ sel.getD t 0 < NR)
    (hEW : ∀ j < N, B.a aEW j = σ j ∧ σ j < N)
    (hRU : ∀ i < NR, B.a aRU i = ru i) (hRC : ∀ i < NR, B.a aRC i = rc i) :
    IRuns K fn_P7 B (N * 300 + 10) (fun B' => Fr [fI, fC, fT, fY] [aRS, aRA] B B' ∧
      ∀ j < N, B'.a aRS j = ru (fn_e sel σ j) ∧ B'.a aRA j = rc (fn_e sel σ j)) := by
  have hKN : N + 1 ≤ K := by unfold Room at hK; omega
  refine (fn_for fI fC fN (by decide) (by decide) (by decide) (by decide) (by decide) _ N
    (fun k B' => Fr [fI, fC, fT, fY] [aRS, aRA] B B' ∧
      ∀ j < k, B'.a aRS j = ru (fn_e sel σ j) ∧ B'.a aRA j = rc (fn_e sel σ j)) B hN hone hKN
    (fun k B' w h => ⟨⟨fn_Fr_setv h.1 _ (by decide) w, h.2⟩, ⟨fn_Fr_setv h.1 _ (by decide) w, h.2⟩⟩)
    ⟨fn_Fr_refl _ _ _, fun v hv => by omega⟩ ?_).mono
    (by have : wcost fn_b7 ≤ 280 := by decide
        nlinarith) (fun B' h => h)
  intro k hk B1 hB hi ho
  obtain ⟨hFr, hv⟩ := hB
  obtain ⟨eEW, hs⟩ := hEW k hk
  obtain ⟨eET, he⟩ := hET (σ k) hs
  have eEW' : B1.a aEW k = σ k := by rw [hFr.2.1 aEW (by decide)]; exact eEW
  have eET' : B1.a aET (σ k) = sel.getD (σ k) 0 := by rw [hFr.2.1 aET (by decide)]; exact eET
  have eRU' : B1.a aRU (sel.getD (σ k) 0) = ru (sel.getD (σ k) 0) := by
    rw [hFr.2.1 aRU (by decide)]; exact hRU _ he
  have eRC' : B1.a aRC (sel.getD (σ k) 0) = rc (sel.getD (σ k) 0) := by
    rw [hFr.2.1 aRC (by decide)]; exact hRC _ he
  have wk : IWin K (k : ℤ) := fn_win hK (by omega) (by push_cast; omega)
  have ws : IWin K (σ k : ℤ) := fn_win hK (by omega) (by push_cast; omega)
  have we : IWin K (sel.getD (σ k) 0 : ℤ) := fn_win hK (by omega) (by push_cast; omega)
  simp only [fn_b7, seqs, wp, fT, fY, fI, fC, vONE, aEW, aET, aRU, aRC, aRS, aRA, ISt.setv_v, ISt.seta_v,
    ISt.setv_a, ISt.seta_a, Fin.reduceEq, if_true, if_false, false_and, true_and, Int.toNat_natCast]
    at hi ho eEW' eET' eRU' eRC' ⊢
  rw [hi, Int.toNat_natCast, eEW', Int.toNat_natCast, eET', Int.toNat_natCast, eRU', eRC']
  refine ⟨wk, ws, we, wk, we, wk, ⟨?_, fun j hj => ?_⟩, trivial⟩
  · repeat (first | apply fn_Fr_seta _ _ (by decide) | apply fn_Fr_setv _ _ (by decide))
    exact hFr
  · by_cases hjk : j = k
    · subst hjk; simp [fn_e]
    · rw [if_neg hjk, if_neg hjk]; exact hv j (by omega)

def fn_P10 : HS := hfor fI fC fG vONE (seqs [.mul fT fI vD, .aset aPtr fI fT])

theorem fn_P10_runs {K : ℕ} (M d R : ℕ) (B : ISt) (hM : B.v fG = M) (hd : B.v vD = d)
    (hone : B.v vONE = 1) (hK : Room K R) (hMR : M * d ≤ R) (hMR' : M ≤ R) :
    IRuns K fn_P10 B (M * 100 + 10) (fun B' => Fr [fI, fC, fT] [aPtr] B B' ∧
      ∀ g < M, B'.a aPtr g = g * d) := by
  have hKN : M + 1 ≤ K := by unfold Room at hK; omega
  refine (fn_for fI fC fG (by decide) (by decide) (by decide) (by decide) (by decide) _ M
    (fun k B' => Fr [fI, fC, fT] [aPtr] B B' ∧ ∀ g < k, B'.a aPtr g = g * d) B hM hone hKN
    (fun k B' w h => ⟨⟨fn_Fr_setv h.1 _ (by decide) w, h.2⟩, ⟨fn_Fr_setv h.1 _ (by decide) w, h.2⟩⟩)
    ⟨fn_Fr_refl _ _ _, fun v hv => by omega⟩ ?_).mono
    (by have : wcost (seqs [.mul fT fI vD, .aset aPtr fI fT]) ≤ 31 := by decide
        nlinarith) (fun B' h => h)
  intro k hk B1 hB hi ho
  have ed : B1.v vD = d := by rw [hB.1.1 vD (by decide)]; exact hd
  have hkd : k * d ≤ M * d := Nat.mul_le_mul_right _ hk.le
  simp only [seqs, wp, fT, fI, fC, vONE, vD, aPtr, ISt.setv_v, ISt.seta_v, ISt.setv_a, ISt.seta_a,
    Fin.reduceEq, if_true, if_false, false_and, true_and, Int.toNat_natCast] at hi ho ed ⊢
  rw [hi, ed]
  refine ⟨fn_absN (R := M * d) (by unfold Room at hK; omega) (by positivity) (by exact_mod_cast hkd),
    fn_win hK (by omega) (by push_cast; omega), ⟨?_, fun g hg => ?_⟩, trivial⟩
  · repeat (first | apply fn_Fr_seta _ _ (by decide) | apply fn_Fr_setv _ _ (by decide))
    exact hB.1
  · rw [Int.toNat_natCast]
    by_cases hgk : g = k
    · subst hgk; simp
    · rw [if_neg hgk]; exact hB.2 g (by omega)

def fn_P12a : HS := hfor fI fC vN vONE (seqs [.aget fT aX2 fI, .aset aX3 fI fT])

theorem fn_P12a_runs {K : ℕ} (n R : ℕ) (B : ISt) (hn : B.v vN = n)
    (hone : B.v vONE = 1) (hK : Room K R) (hnR : n ≤ R) :
    IRuns K fn_P12a B (n * 100 + 10) (fun B' => Fr [fI, fC, fT] [aX3] B B' ∧
      ∀ v < n, B'.a aX3 v = B.a aX2 v) := by
  have hKN : n + 1 ≤ K := by unfold Room at hK; omega
  refine (fn_for fI fC vN (by decide) (by decide) (by decide) (by decide) (by decide) _ n
    (fun k B' => Fr [fI, fC, fT] [aX3] B B' ∧ ∀ v < k, B'.a aX3 v = B.a aX2 v) B hn hone hKN
    (fun k B' w h => ⟨⟨fn_Fr_setv h.1 _ (by decide) w, h.2⟩, ⟨fn_Fr_setv h.1 _ (by decide) w, h.2⟩⟩)
    ⟨fn_Fr_refl _ _ _, fun v hv => by omega⟩ ?_).mono
    (by have : wcost (seqs [.aget fT aX2 fI, .aset aX3 fI fT]) ≤ 60 := by decide
        nlinarith) (fun B' h => h)
  intro k hk B1 hB hi ho
  have e2 : B1.a aX2 = B.a aX2 := hB.1.2.1 aX2 (by decide)
  simp only [seqs, wp, fT, fI, fC, vONE, aX2, aX3, ISt.setv_v, ISt.seta_v, ISt.setv_a, ISt.seta_a,
    Fin.reduceEq, if_true, if_false, false_and, true_and, Int.toNat_natCast] at hi ho e2 ⊢
  rw [hi, Int.toNat_natCast]
  refine ⟨fn_win hK (by omega) (by push_cast; omega), fn_win hK (by omega) (by push_cast; omega),
    ⟨?_, fun g hg => ?_⟩, trivial⟩
  · repeat (first | apply fn_Fr_seta _ _ (by decide) | apply fn_Fr_setv _ _ (by decide))
    exact hB.1
  · by_cases hgk : g = k
    · subst hgk; simp [e2]
    · rw [if_neg hgk]; exact hB.2 g (by omega)

def fn_P12b : HS := hfor fI fC fCnt vONE (seqs [.aget fY aAcc fI, fn_ifEq fY vR fD .skip (.aset aX3 fY vONE)])

open Classical in
theorem fn_P12b_runs {K : ℕ} (n R r : ℕ) (gl : List ℕ) (f2 : ℕ → Prop) (B : ISt)
    (hc : B.v fCnt = gl.length) (hr : B.v vR = r) (hrn : r < n)
    (hone : B.v vONE = 1) (hK : Room K R) (hnR : n ≤ R) (hlR : gl.length ≤ R)
    (hAcc : ∀ k < gl.length, B.a aAcc k = gl.getD k 0) (hgl : ∀ v ∈ gl, v < n)
    (h3 : ∀ v < n, B.a aX3 v = if f2 v then 1 else 0) :
    IRuns K fn_P12b B (gl.length * 200 + 10) (fun B' => Fr (scratchV 40) [aX3] B B' ∧
      ∀ v < n, B'.a aX3 v = if f2 v ∨ (v ∈ gl ∧ v ≠ r) then 1 else 0) := by
  have hKN : gl.length + 1 ≤ K := by unfold Room at hK; omega
  refine (fn_for fI fC fCnt (by decide) (by decide) (by decide) (by decide) (by decide) _ gl.length
    (fun k B' => Fr (scratchV 40) [aX3] B B' ∧ ∀ v < n,
      B'.a aX3 v = if f2 v ∨ (∃ k' < k, gl.getD k' 0 = v ∧ v ≠ r) then 1 else 0) B hc hone hKN
    (fun k B' w h => ⟨⟨fn_Fr_setv h.1 _ (by decide) w, h.2⟩, ⟨fn_Fr_setv h.1 _ (by decide) w, h.2⟩⟩)
    ⟨fn_Fr_refl _ _ _, fun v hv => by simp [h3 v hv]⟩ ?_).mono
    (by have : wcost (seqs [.aget fY aAcc fI, fn_ifEq fY vR fD .skip (.aset aX3 fY vONE)]) ≤ 190 := by
          decide
        nlinarith) ?_
  swap
  · intro B' h
    refine ⟨h.1, fun v hv => ?_⟩
    rw [h.2 v hv]
    congr 1
    apply propext
    constructor
    · rintro (h | ⟨k', hk', e, hne⟩)
      · exact Or.inl h
      · refine Or.inr ⟨?_, hne⟩; rw [← e, List.getD_eq_getElem _ _ hk']; exact List.getElem_mem _
    · rintro (h | ⟨hm, hne⟩)
      · exact Or.inl h
      · obtain ⟨k', hk', e⟩ := List.getElem_of_mem hm
        exact Or.inr ⟨k', hk', by rw [List.getD_eq_getElem _ _ hk', e], hne⟩
  intro k hk B1 hB hi ho
  have eA : B1.a aAcc k = gl.getD k 0 := by rw [hB.1.2.1 aAcc (by decide)]; exact hAcc k hk
  have er : B1.v vR = r := by rw [hB.1.1 vR (by decide)]; exact hr
  have hgk : gl.getD k 0 < n := by
    apply hgl; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _
  have hinv := hB.2
  simp only [seqs, wp, fY, fI, fC, fD, vONE, vR, aAcc, aX3, ISt.setv_v, ISt.seta_v, ISt.setv_a,
    ISt.seta_a, Fin.reduceEq, if_true, if_false, false_and, true_and, Int.toNat_natCast] at hi ho eA er hinv ⊢
  rw [hi, Int.toNat_natCast, eA]
  refine ⟨fn_win hK (by omega) (by push_cast; omega), ?_⟩
  apply fn_wp_ifEq _ _ _ (by decide) (by decide)
  · simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false, er]
    exact fn_abs hK (by rw [abs_le]; constructor <;> omega)
  · intro h w
    simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false, er] at h
    have h' : gl.getD k 0 = r := by exact_mod_cast h
    simp only [wp]
    refine ⟨⟨?_, fun v hv => ?_⟩, by simp [hi], by simp, by simp⟩
    · repeat (first | apply fn_Fr_seta _ _ (by decide) | apply fn_Fr_setv _ _ (by decide))
      exact hB.1
    · simp only [ISt.setv_a]
      rw [hinv v hv]
      congr 1; apply propext
      constructor
      · rintro (h | ⟨k', hk', e, hne⟩)
        · exact Or.inl h
        · exact Or.inr ⟨k', by omega, e, hne⟩
      · rintro (h | ⟨k', hk', e, hne⟩)
        · exact Or.inl h
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk' | rfl
          · exact Or.inr ⟨k', hk', e, hne⟩
          · exact absurd (e.symm.trans h') hne
  · intro h w
    simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false, er] at h
    have h' : gl.getD k 0 ≠ r := fun e => h (by rw [e])
    simp only [wp, ISt.setv_v, Fin.reduceEq, if_true, if_false, Int.toNat_natCast]
    refine ⟨fn_win hK (by omega) (by push_cast; omega), ⟨?_, fun v hv => ?_⟩, by simp [hi], by simp,
      by simp⟩
    · repeat (first | apply fn_Fr_seta _ _ (by decide) | apply fn_Fr_setv _ _ (by decide))
      exact hB.1
    · simp only [ISt.seta_a, ISt.setv_a, true_and]
      by_cases hvk : v = gl.getD k 0
      · rw [if_pos hvk, ho, if_pos (Or.inr ⟨k, by omega, hvk.symm, by rw [hvk]; exact h'⟩)]
      · rw [if_neg hvk, hinv v hv]
        congr 1; apply propext
        constructor
        · rintro (h | ⟨k', hk', e, hne⟩)
          · exact Or.inl h
          · exact Or.inr ⟨k', by omega, e, hne⟩
        · rintro (h | ⟨k', hk', e, hne⟩)
          · exact Or.inl h
          · rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk' | rfl
            · exact Or.inr ⟨k', hk', e, hne⟩
            · exact absurd e.symm hvk

def fn_b13 : HS := seqs [.aget fT aPart fI, fn_ifEq fT fI fD
  (seqs [.aget fT aFlag fI, .setc fZ 0, fn_ifEq fT fZ fD (.aset aGP fI vN) .skip]) .skip]

def fn_P13 : HS := hfor fI fC vN vONE fn_b13

open Classical in
theorem fn_P13_runs {K : ℕ} (n R : ℕ) (p' : ℕ → ℕ) (B : ISt) (hn : B.v vN = n)
    (hone : B.v vONE = 1) (hK : Room K R) (hnR : n ≤ R) (hp' : RepMap n p')
    (hPa : ∀ v < n, B.a aPart v = p' v)
    (hFl : ∀ v < n, p' v = v → 0 ≤ B.a aFlag v ∧ B.a aFlag v ≤ 1) :
    IRuns K fn_P13 B (n * 300 + 10) (fun B' => Fr (scratchV 40) [aGP] B B' ∧
      ∀ v < n, B'.a aGP v = if p' v = v ∧ B.a aFlag v = 0 then (n : ℤ) else B.a aGP v) := by
  have hKN : n + 1 ≤ K := by unfold Room at hK; omega
  refine (fn_for fI fC vN (by decide) (by decide) (by decide) (by decide) (by decide) _ n
    (fun k B' => Fr (scratchV 40) [aGP] B B' ∧ ∀ v < n,
      B'.a aGP v = if v < k ∧ p' v = v ∧ B.a aFlag v = 0 then (n : ℤ) else B.a aGP v) B hn hone hKN
    (fun k B' w h => ⟨⟨fn_Fr_setv h.1 _ (by decide) w, h.2⟩, ⟨fn_Fr_setv h.1 _ (by decide) w, h.2⟩⟩)
    ⟨fn_Fr_refl _ _ _, fun v hv => by simp⟩ ?_).mono
    (by have : wcost fn_b13 ≤ 290 := by decide
        nlinarith) (fun B' h => ⟨h.1, fun v hv => by rw [h.2 v hv]; simp [hv]⟩)
  intro k hk B1 hB hi ho
  have ePa : B1.a aPart k = p' k := by rw [hB.1.2.1 aPart (by decide)]; exact hPa k hk
  have eFl : B1.a aFlag = B.a aFlag := hB.1.2.1 aFlag (by decide)
  have en : B1.v vN = n := by rw [hB.1.1 vN (by decide)]; exact hn
  have hinv := hB.2
  have hp'k := hp' k hk
  have wk : IWin K (k : ℤ) := fn_win hK (by omega) (by push_cast; omega)
  simp only [fn_b13, seqs, wp, fT, fI, fC, fD, fZ, vONE, vN, ISt.setv_v, ISt.seta_v,
    ISt.setv_a, ISt.seta_a, Fin.reduceEq, if_true, if_false, false_and, true_and,
    Int.toNat_natCast] at hi ho ePa eFl en hinv ⊢
  rw [hi, Int.toNat_natCast, ePa]
  refine ⟨wk, ?_⟩
  have keep : ∀ (B' : ISt), Fr (scratchV 40) [aGP] B1 B' → B'.a aGP = B1.a aGP → B'.v 20 = k →
      B'.v 21 = B1.v 21 → B'.v 48 = B1.v 48 → ¬ (p' k = k ∧ B.a aFlag k = 0) →
      (Fr (scratchV 40) [aGP] B B' ∧ ∀ v < n,
        B'.a aGP v = if v < k + 1 ∧ p' v = v ∧ B.a aFlag v = 0 then (n : ℤ) else B.a aGP v) ∧
      B'.v 20 = k ∧ B'.v 21 = B1.v 21 ∧ B'.v 48 = B1.v 48 := by
    intro B' h1 h2 h3 h4 h5 hc
    refine ⟨⟨fn_Fr_trans hB.1 h1, fun v hv => ?_⟩, h3, h4, h5⟩
    rw [h2, hinv v hv]
    by_cases hvk : v = k
    · subst hvk; rw [if_neg (fun h => absurd h.1 (lt_irrefl _)), if_neg (fun h => hc h.2)]
    · congr 1; apply propext; constructor
      · rintro ⟨a, b⟩; exact ⟨by omega, b⟩
      · rintro ⟨a, b⟩; exact ⟨by omega, b⟩
  apply fn_wp_ifEq _ _ _ (by decide) (by decide)
  · simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false, hi]
    exact fn_abs hK (by rw [abs_le]; constructor <;> omega)
  · intro h w
    simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false, hi] at h
    have h' : p' k = k := by exact_mod_cast h
    have hfl := hFl k hk h'
    simp only [seqs, wp, ISt.setv_v, ISt.setv_a, Fin.reduceEq, if_true, if_false, hi, Int.toNat_natCast,
      eFl]
    refine ⟨wk, by simp, ?_⟩
    apply fn_wp_ifEq _ _ _ (by decide) (by decide)
    · simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false]
      exact fn_abs hK (by rw [abs_le]; constructor <;> omega)
    · intro h2 w2
      simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false] at h2
      simp only [wp, ISt.setv_v, Fin.reduceEq, if_true, if_false, hi, Int.toNat_natCast]
      refine ⟨wk, ⟨?_, fun v hv => ?_⟩, by simp [hi], by simp, by simp⟩
      · repeat (first | apply fn_Fr_seta _ _ (by decide) | apply fn_Fr_setv _ _ (by decide))
        exact hB.1
      · simp only [ISt.seta_a, ISt.setv_a, true_and, ISt.setv_v, Fin.reduceEq, if_false, en]
        by_cases hvk : v = k
        · subst hvk; simp [h', h2]
        · rw [if_neg hvk, hinv v hv]
          congr 1; apply propext; constructor
          · rintro ⟨a, b⟩; exact ⟨by omega, b⟩
          · rintro ⟨a, b⟩; exact ⟨by omega, b⟩
    · intro h2 w2
      simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false] at h2
      simp only [wp]
      apply keep
      · repeat (first | apply fn_Fr_seta _ _ (by decide) | apply fn_Fr_setv _ _ (by decide))
        exact fn_Fr_refl _ _ _
      all_goals simp [hi]
      exact fun _ => h2
  · intro h w
    simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false, hi] at h
    have h' : p' k ≠ k := fun e => h (by rw [e])
    simp only [wp]
    apply keep
    · repeat (first | apply fn_Fr_seta _ _ (by decide) | apply fn_Fr_setv _ _ (by decide))
      exact fn_Fr_refl _ _ _
    all_goals simp [hi]
    exact fun e => absurd e h'

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def fn_b14 : HS := seqs [.aget fY aRC fI, .aget fX aPart fY, .aget fT aRU fI, .aget fT aPO fT,
  .aget fT aPart fT, fn_ifEq fT fX fD .skip (seqs [.aget fW aRW fI, .mul fW vTH fW,
    fn_ifLt vLN fW fD (seqs [.aget fT aRU fI, .aset aGP fX fT]) .skip])]

def fn_P14 : HS := hfor fI fC vNR vONE fn_b14

def fn_cond (p p' ru rc rw : ℕ → ℕ) (LN th : ℕ) (i : ℕ) : Prop :=
  p' (p (ru i)) ≠ p' (rc i) ∧ (LN : ℤ) < th * rw i

def fn_I14 (B : ISt) (p p' ru rc rw : ℕ → ℕ) (LN th : ℕ) (k : ℕ) (B' : ISt) : Prop :=
  Fr (scratchV 40) [aGP] B B' ∧ ∀ v, (B'.a aGP v = B.a aGP v ∧
      ∀ i < k, fn_cond p p' ru rc rw LN th i → p' (rc i) ≠ v) ∨
    (∃ i < k, fn_cond p p' ru rc rw LN th i ∧ p' (rc i) = v ∧ B'.a aGP v = ru i)

theorem fn_P14_runs {K : ℕ} (n NR R S LN th : ℕ) (p p' ru rc rw : ℕ → ℕ) (B : ISt)
    (hNR : B.v vNR = NR) (hone : B.v vONE = 1) (hK : Room K R) (hnR : n ≤ R) (hNRR : NR ≤ R)
    (hth : B.v vTH = th) (hLN : B.v vLN = LN) (hTS : LN + th * S ≤ K)
    (hp : RepMap n p) (hp' : RepMap n p')
    (hPO : ∀ v < n, B.a aPO v = p v) (hPa : ∀ v < n, B.a aPart v = p' v)
    (hRU : ∀ i < NR, B.a aRU i = ru i ∧ ru i < n) (hRC : ∀ i < NR, B.a aRC i = rc i ∧ rc i < n)
    (hRW : ∀ i < NR, B.a aRW i = rw i ∧ rw i ≤ S) :
    IRuns K fn_P14 B (NR * 600 + 10) (fn_I14 B p p' ru rc rw LN th NR) := by
  have hKN : NR + 1 ≤ K := by unfold Room at hK; omega
  refine (fn_for fI fC vNR (by decide) (by decide) (by decide) (by decide) (by decide) _ NR
    (fn_I14 B p p' ru rc rw LN th) B hNR hone hKN
    (fun k B' w h => ⟨⟨fn_Fr_setv h.1 _ (by decide) w, h.2⟩, ⟨fn_Fr_setv h.1 _ (by decide) w, h.2⟩⟩)
    ⟨fn_Fr_refl _ _ _, fun v => Or.inl ⟨rfl, fun i hi => by omega⟩⟩ ?_).mono
    (by have : wcost fn_b14 ≤ 590 := by decide
        nlinarith) (fun B' h => h)
  intro k hk B1 hB hi ho
  obtain ⟨eRU, hru⟩ := hRU k hk
  obtain ⟨eRC, hrc⟩ := hRC k hk
  obtain ⟨eRW, hrw⟩ := hRW k hk
  have hFr := hB.1
  have hinv := hB.2
  have eRU' : B1.a aRU k = ru k := by rw [hFr.2.1 aRU (by decide)]; exact eRU
  have eRC' : B1.a aRC k = rc k := by rw [hFr.2.1 aRC (by decide)]; exact eRC
  have eRW' : B1.a aRW k = rw k := by rw [hFr.2.1 aRW (by decide)]; exact eRW
  have eq1 : B1.a aPart (rc k) = p' (rc k) := by rw [hFr.2.1 aPart (by decide)]; exact hPa _ hrc
  have hpu := hp _ hru
  have eq2 : B1.a aPO (ru k) = p (ru k) := by rw [hFr.2.1 aPO (by decide)]; exact hPO _ hru
  have eq3 : B1.a aPart (p (ru k)) = p' (p (ru k)) := by rw [hFr.2.1 aPart (by decide)]; exact hPa _ hpu.1
  have eth : B1.v vTH = th := by rw [hFr.1 vTH (by decide)]; exact hth
  have eLN : B1.v vLN = LN := by rw [hFr.1 vLN (by decide)]; exact hLN
  have hq := hp' _ hrc
  have hq2 := hp' _ hpu.1
  have wk : IWin K (k : ℤ) := fn_win hK (by omega) (by push_cast; omega)
  have wn : ∀ x : ℕ, x < n → IWin K (x : ℤ) := fun x hx => fn_win hK (by omega) (by push_cast; omega)
  simp only [fn_b14, seqs, wp, fT, fI, fC, fD, fX, fY, fW, vONE, vTH, vLN, ISt.setv_v, ISt.seta_v,
    ISt.setv_a, Fin.reduceEq, if_true, if_false, false_and, true_and,
    Int.toNat_natCast] at hi ho eth eLN ⊢
  rw [hi, Int.toNat_natCast, eRC', Int.toNat_natCast, eq1, eRU', Int.toNat_natCast, eq2,
    Int.toNat_natCast, eq3]
  refine ⟨wk, wn _ hrc, wk, wn _ hru, wn _ hpu.1, ?_⟩
  have keep : ∀ (B' : ISt), Fr (scratchV 40) [aGP] B1 B' → B'.a aGP = B1.a aGP → B'.v 20 = k →
      B'.v 21 = B1.v 21 → B'.v 48 = B1.v 48 → ¬ fn_cond p p' ru rc rw LN th k →
      fn_I14 B p p' ru rc rw LN th (k + 1) B' ∧ B'.v 20 = k ∧ B'.v 21 = B1.v 21 ∧ B'.v 48 = B1.v 48 := by
    intro B' h1 h2 h3 h4 h5 hc
    refine ⟨⟨fn_Fr_trans hFr h1, fun v => ?_⟩, h3, h4, h5⟩
    rw [h2]
    rcases hinv v with ⟨a, b⟩ | ⟨i, hi', c, d, e⟩
    · refine Or.inl ⟨a, fun i hi' hci => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hi' | rfl
      · exact b i hi' hci
      · exact absurd hci hc
    · exact Or.inr ⟨i, by omega, c, d, e⟩
  apply fn_wp_ifEq _ _ _ (by decide) (by decide)
  · simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false]
    exact fn_abs hK (by rw [abs_le]; constructor <;> omega)
  · intro h w
    simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false] at h
    have hc : ¬ fn_cond p p' ru rc rw LN th k := fun hc => hc.1 (by exact_mod_cast h)
    simp only [wp]
    apply keep
    · repeat (first | apply fn_Fr_seta _ _ (by decide) | apply fn_Fr_setv _ _ (by decide))
      exact fn_Fr_refl _ _ _
    all_goals try simp [hi]
    exact hc
  · intro h w
    simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false] at h
    have h' : p' (p (ru k)) ≠ p' (rc k) := fun e => h (by rw [e])
    have hthS : th * rw k ≤ th * S := Nat.mul_le_mul_left _ hrw
    have hthS' : (th : ℤ) * rw k ≤ th * S := by exact_mod_cast hthS
    have hthK : (LN : ℤ) + th * S ≤ K := by exact_mod_cast hTS
    have h0 : (0 : ℤ) ≤ (th : ℤ) * rw k := by positivity
    simp only [seqs, wp, ISt.setv_v, ISt.setv_a, Fin.reduceEq, if_true, if_false, hi, Int.toNat_natCast,
      eRW', eth]
    refine ⟨wk, by rw [abs_le]; constructor <;> omega, ?_⟩
    apply fn_wp_ifLt
    · simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false, eLN]
      rw [abs_le]; constructor <;> omega
    · intro h2 w2
      simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false, eLN] at h2
      have hc : fn_cond p p' ru rc rw LN th k := ⟨h', h2⟩
      simp only [seqs, wp, ISt.setv_v, ISt.setv_a, Fin.reduceEq, if_true, if_false, hi, Int.toNat_natCast,
        eRU']
      refine ⟨wk, wn _ hq.1, ⟨?_, fun v => ?_⟩, by simp [hi], by simp, by simp⟩
      · repeat (first | apply fn_Fr_seta _ _ (by decide) | apply fn_Fr_setv _ _ (by decide))
        exact hFr
      · simp only [ISt.seta_a, true_and]
        by_cases hv : v = p' (rc k)
        · rw [if_pos hv]; exact Or.inr ⟨k, by omega, hc, hv.symm, rfl⟩
        · rw [if_neg hv]
          rcases hinv v with ⟨a, b⟩ | ⟨i, hi', c, d, e⟩
          · refine Or.inl ⟨a, fun i hi' hci => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hi' | rfl
            · exact b i hi' hci
            · exact fun e => hv e.symm
          · exact Or.inr ⟨i, by omega, c, d, e⟩
    · intro h2 w2
      simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false, eLN] at h2
      have hc : ¬ fn_cond p p' ru rc rw LN th k := fun hc => h2 hc.2
      simp only [wp]
      apply keep
      · repeat (first | apply fn_Fr_seta _ _ (by decide) | apply fn_Fr_setv _ _ (by decide))
        exact fn_Fr_refl _ _ _
      all_goals try simp [hi]
      exact hc

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def fn_b9i : HS := seqs [.add fT fA fJ, .aget fT aCol fT, .aget fY aRS fT, .mul fT fG vD, .add fT fT fK,
  .aset aFin fT fY, .add fK fK vONE, fn_ifEq fK vD fD (seqs [.add fG fG vONE, .setc fK 0]) .skip]

def fn_b9p : HS := seqs [.aget fA aComp fI, .add fT fI vONE, .aget fL aComp fT, .sub fL fL fA, .setc fK 0]

def fn_b9 : HS := .seq fn_b9p (hfor fJ fCJ fL vONE fn_b9i)

def fn_P9 : HS := seqs [.setc fG 0, hfor fI fC vN vONE fn_b9]

theorem fn_NG_snoc (d : ℕ) (ls : List (List ℕ)) (l : List ℕ) :
    fn_NG d (ls ++ [l]) = fn_NG d ls + l.length / d := by
  simp [fn_NG, List.map_append, List.sum_append]

theorem fn_FL_snoc (d : ℕ) (ls : List (List ℕ)) (l : List ℕ) :
    fn_FL d (ls ++ [l]) = fn_FL d ls ++ l.take (l.length / d * d) := by
  simp [fn_FL, List.flatMap_append]

def fn_I9i (B : ISt) (d x G0 : ℕ) (C0 : ℤ) (stx len : ℕ) (FL tlx : List ℕ) (t : ℕ) (B' : ISt) : Prop :=
  Fr (scratchV 40) [aFin] B B' ∧ B'.v fA = stx ∧ B'.v fL = len ∧ B'.v fI = x ∧ B'.v fC = C0 ∧
    (∃ q k, t = q * d + k ∧ k < d ∧ B'.v fG = (G0 + q : ℕ) ∧ B'.v fK = k) ∧
    (∀ s < G0 * d, B'.a aFin s = FL.getD s 0) ∧
    (∀ t' < t, B'.a aFin (G0 * d + t') = tlx.getD t' 0)

set_option maxHeartbeats 1000000 in
theorem fn_P9i_runs {K : ℕ} (N R d x G0 : ℕ) (C0 : ℤ) (stx len : ℕ) (FL tlx : List ℕ) (B0 B : ISt)
    (hK : Room K R) (hNR : N ≤ R) (hd : 1 ≤ d) (hdR : d ≤ R) (hG0 : G0 * d ≤ stx) (hsl : stx + len ≤ N)
    (hD : B.v vD = d) (hone : B.v vONE = 1) (hL : B.v fL = len) (hA : B.v fA = stx)
    (hI : B.v fI = x) (hC : B.v fC = C0) (hG : B.v fG = G0) (hKk : B.v fK = 0)
    (hFr : Fr (scratchV 40) [aFin] B0 B) (hold : ∀ s < G0 * d, B.a aFin s = FL.getD s 0)
    (hord : ∀ t < len, ∃ j < N, B.a aCol (stx + t) = j ∧ B.a aRS j = tlx.getD t 0) :
    IRuns K (hfor fJ fCJ fL vONE fn_b9i) B (len * (wcost fn_b9i + 7) + 10)
      (fn_I9i B0 d x G0 C0 stx len FL tlx len) := by
  have hKN : len + 1 ≤ K := by unfold Room at hK; omega
  have hNK : (N : ℤ) + 1 ≤ K := by unfold Room at hK; push_cast; omega
  have hdK : (d : ℤ) + 1 ≤ K := by unfold Room at hK; push_cast; omega
  refine fn_for fJ fCJ fL (by decide) (by decide) (by decide) (by decide) (by decide) _ len
    (fn_I9i B0 d x G0 C0 stx len FL tlx) B hL hone hKN
    (fun k B' w h => ⟨?_, ?_⟩) ⟨hFr, hA, hL, hI, hC, ⟨0, 0, by simp, by omega, by simp [hG], hKk⟩, hold,
      fun t' ht' => by omega⟩ ?_
  · obtain ⟨h1, h2, h3, h4, h5, ⟨q, k', h6, h7, h8, h9⟩, h10, h11⟩ := h
    exact ⟨fn_Fr_setv h1 _ (by decide) w, by simpa [fA, fJ] using h2, by simpa [fL, fJ] using h3,
      by simpa [fI, fJ] using h4, by simpa [fC, fJ] using h5,
      ⟨q, k', h6, h7, by simpa [fG, fJ] using h8, by simpa [fK, fJ] using h9⟩, h10, h11⟩
  · obtain ⟨h1, h2, h3, h4, h5, ⟨q, k', h6, h7, h8, h9⟩, h10, h11⟩ := h
    exact ⟨fn_Fr_setv h1 _ (by decide) w, by simpa [fA, fCJ] using h2, by simpa [fL, fCJ] using h3,
      by simpa [fI, fCJ] using h4, by simpa [fC, fCJ] using h5,
      ⟨q, k', h6, h7, by simpa [fG, fCJ] using h8, by simpa [fK, fCJ] using h9⟩, h10, h11⟩
  intro t ht B1 hB hj ho
  obtain ⟨h1, h2, h3, h4, h5, ⟨q, k', h6, h7, h8, h9⟩, h10, h11⟩ := hB
  obtain ⟨j, hjN, eCol, eRS⟩ := hord t ht
  have eCol' : B1.a aCol (stx + t) = j := by
    rw [h1.2.1 aCol (by decide), ← hFr.2.1 aCol (by decide)]; exact eCol
  have eRS' : B1.a aRS j = tlx.getD t 0 := by
    rw [h1.2.1 aRS (by decide), ← hFr.2.1 aRS (by decide)]; exact eRS
  have eD : B1.v vD = d := by rw [h1.1 vD (by decide), ← hFr.1 vD (by decide)]; exact hD
  have hqd : q * d ≤ t := by omega
  have hidx : (G0 + q) * d + k' = G0 * d + t := by rw [h6, Nat.add_mul]; omega
  simp only [fn_b9i, seqs, wp, fT, fA, fJ, fCJ, fY, fG, fD, fK, vD, vONE, ISt.setv_v, ISt.setv_a,
    Fin.reduceEq, if_true, if_false, Int.toNat_natCast] at hj ho eD h2 h8 h9 ⊢
  rw [h2, hj, h8, h9, eD, ho]
  have e1 : ((stx : ℤ) + t).toNat = stx + t := by omega
  rw [e1, eCol', Int.toNat_natCast, eRS']
  have e2 : ((G0 + q : ℕ) : ℤ) * d + k' = ((G0 * d + t : ℕ) : ℤ) := by exact_mod_cast hidx
  rw [e2, Int.toNat_natCast]
  have hb1 : (G0 * d + t : ℕ) < N := by omega
  have hb2 : (G0 + q) * d ≤ N := by omega
  simp only [ISt.setv_v, ISt.seta_v, Fin.reduceEq, if_true, if_false, h9, ho]
  have hm : (0 : ℤ) ≤ ((G0 + q : ℕ) : ℤ) * d := by positivity
  have hm2 : ((G0 + q : ℕ) : ℤ) * d ≤ K := by exact_mod_cast (show (G0 + q) * d ≤ K by unfold Room at hK; omega)
  refine ⟨by rw [abs_le]; constructor <;> omega, fn_win hK (by omega) (by push_cast; omega),
    fn_win hK (by omega) (by push_cast; omega), by rw [abs_of_nonneg hm]; exact hm2,
    fn_absN (R := N) (by unfold Room at hK; omega) (by positivity) (by exact_mod_cast hb1.le),
    fn_win hK (by omega) (by push_cast; omega), by rw [abs_le]; constructor <;> omega, ?_⟩
  have fin : (∀ s < G0 * d, (B1.seta aFin (G0 * d + t) (tlx.getD t 0)).a aFin s = FL.getD s 0) ∧
      (∀ t' < t + 1, (B1.seta aFin (G0 * d + t) (tlx.getD t 0)).a aFin (G0 * d + t') = tlx.getD t' 0) := by
    constructor
    · intro s hs; simp only [ISt.seta_a, true_and]; rw [if_neg (by omega)]
      exact h10 s hs
    · intro t' ht'; simp only [ISt.seta_a, true_and]
      by_cases e : t' = t
      · subst e; simp
      · rw [if_neg (by omega)]; exact h11 t' (by omega)
  apply fn_wp_ifEq _ _ _ (by decide) (by decide)
  · simp only [ISt.setv_v, ISt.seta_v, Fin.reduceEq, if_true, if_false, eD, h9, ho]
    rw [abs_le]; constructor <;> omega
  · intro h w
    simp only [ISt.setv_v, ISt.seta_v, Fin.reduceEq, if_true, if_false, eD, h9, ho] at h
    have hk1 : k' + 1 = d := by omega
    simp only [seqs, wp, ISt.setv_v, ISt.seta_v, ISt.setv_a, Fin.reduceEq, if_true, if_false, h8, ho]
    have hGq : G0 + q ≤ N := le_trans (Nat.le_mul_of_pos_right _ hd) hb2
    refine ⟨by rw [abs_le]; constructor <;> push_cast <;> omega, by simp, ⟨?_, ?_, ?_, ?_, ?_,
      ⟨q + 1, 0, ?_, by omega, ?_, by simp [fK]⟩, fin.1, fin.2⟩, hj, trivial, trivial⟩
    · repeat (first | apply fn_Fr_seta _ _ (by decide) | apply fn_Fr_setv _ _ (by decide))
      exact h1
    · simpa [fA] using h2
    · simpa [fL] using h3
    · simpa [fI] using h4
    · simpa [fC] using h5
    · rw [Nat.add_mul]; omega
    · simp only [fG, ISt.setv_v, Fin.reduceEq, if_true, if_false]; push_cast; ring
  · intro h w
    simp only [ISt.setv_v, ISt.seta_v, Fin.reduceEq, if_true, if_false, eD, h9, ho] at h
    have hk1 : k' + 1 ≠ d := fun e => h (by rw [← e]; push_cast; ring)
    simp only [wp, ISt.setv_v, ISt.seta_v, ISt.setv_a, Fin.reduceEq, if_true, if_false, h8, ho]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ⟨q, k' + 1, by omega, by omega, ?_, ?_⟩, fin.1, fin.2⟩,
      hj, trivial, trivial⟩
    · repeat (first | apply fn_Fr_seta _ _ (by decide) | apply fn_Fr_setv _ _ (by decide))
      exact h1
    · simpa [fA] using h2
    · simpa [fL] using h3
    · simpa [fI] using h4
    · simpa [fC] using h5
    · simpa [fG] using h8
    · simp [fK, h9]

theorem fn_st_mono (n : ℕ) (st : ℕ → ℕ) (tl : ℕ → List ℕ)
    (hstep : ∀ c < n, st (c + 1) = st c + (tl c).length) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    st a ≤ st b := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with e | lt
    · rw [e]
    · rw [hstep b (by omega)]; have := ih (by omega) (by omega); omega

theorem fn_sum_len (n : ℕ) (st : ℕ → ℕ) (tl : ℕ → List ℕ)
    (hstep : ∀ c < n, st (c + 1) = st c + (tl c).length) :
    ∀ X ≤ n, ∑ k ∈ Finset.range X, (tl k).length + st 0 = st X := by
  intro X
  induction X with
  | zero => simp
  | succ X ih => intro hX; rw [Finset.sum_range_succ, hstep X (by omega), ← ih (by omega)]; ring

def fn_I9 (B : ISt) (d : ℕ) (st : ℕ → ℕ) (tl : ℕ → List ℕ) (X : ℕ) (B' : ISt) : Prop :=
  Fr (scratchV 40) [aFin] B B' ∧ B'.v fG = fn_NG d ((List.range X).map tl) ∧
    fn_NG d ((List.range X).map tl) * d ≤ st X ∧
    ∀ s < fn_NG d ((List.range X).map tl) * d, B'.a aFin s = (fn_FL d ((List.range X).map tl)).getD s 0

set_option maxHeartbeats 1000000 in
theorem fn_P9_runs {K : ℕ} (n N R d : ℕ) (st : ℕ → ℕ) (tl : ℕ → List ℕ) (B : ISt)
    (hn : B.v vN = n) (hone : B.v vONE = 1) (hD : B.v vD = d) (hd : 1 ≤ d) (hdR : d ≤ R)
    (hK : Room K R) (hNR : N ≤ R) (hnR : n ≤ R)
    (hst : ∀ c ≤ n, B.a aComp c = st c) (hstep : ∀ c < n, st (c + 1) = st c + (tl c).length)
    (hstN : st n ≤ N)
    (hord : ∀ c < n, ∀ t < (tl c).length, ∃ j < N, B.a aCol (st c + t) = j ∧
      B.a aRS j = (tl c).getD t 0) :
    IRuns K fn_P9 B ((n + N + 1) * 600) (fn_I9 B d st tl n) := by
  have hKn : n + 1 ≤ K := by unfold Room at hK; omega
  have c0 : |(0 : ℤ)| ≤ (K : ℤ) := by simp
  have wp9 : wcost fn_b9p ≤ 100 := by decide
  have wi9 : wcost fn_b9i ≤ 200 := by decide
  have hsum := fn_sum_len n st tl hstep n le_rfl
  unfold fn_P9
  refine (IRuns.seqs_cons (c1 := cC 0) (c2 := (∑ k ∈ Finset.range n,
      ((wcost fn_b9p + ((tl k).length * (wcost fn_b9i + 7) + 10)) + 7) + 10) + 0)
    (P1 := (· = B.setv fG 0)) (IRuns.setc _ _ _ c0) ?_).mono ?_ (fun _ h => h)
  rotate_left
  · have e : ∑ k ∈ Finset.range n, ((wcost fn_b9p + ((tl k).length * (wcost fn_b9i + 7) + 10)) + 7) =
        ∑ k ∈ Finset.range n, (wcost fn_b9p + 17) +
          (∑ k ∈ Finset.range n, (tl k).length) * (wcost fn_b9i + 7) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro _ _; ring
    rw [e, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hL : ∑ k ∈ Finset.range n, (tl k).length ≤ N := by omega
    have : cC 0 = 2 := cC_0
    nlinarith
  intro B1 e; subst e
  refine IRuns.seqs_cons (c2 := 0) (P1 := fn_I9 B d st tl n) ?_
    (fun B3 h => (IRuns.seqs_nil _).mono le_rfl (fun _ e => e ▸ h))
  refine ifor_runs fI fC vN vONE (by decide) (by decide) (by decide) fn_b9 n
    (fun k => wcost fn_b9p + ((tl k).length * (wcost fn_b9i + 7) + 10)) (fn_I9 B d st tl) _
    (by simpa [fG, vN] using hn) (by simpa [fG, vONE] using hone) (by decide) (by decide) hKn ?_ ?_ ?_
  · intro k B' w h
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨⟨fn_Fr_setv h1 _ (by decide) w, by simpa [fG, fI] using h2, h3, h4⟩,
      ⟨fn_Fr_setv h1 _ (by decide) w, by simpa [fG, fC] using h2, h3, h4⟩⟩
  · refine ⟨fn_Fr_setv (fn_Fr_refl _ _ _) _ (by decide) _, by simp [fn_NG], by simp [fn_NG], ?_⟩
    intro s hs; simp [fn_NG] at hs
  intro x hx B1 hB hi hc ho
  obtain ⟨h1, h2, h3, h4⟩ := hB
  have hx1 := hstep x hx
  have hsn : st (x + 1) ≤ st n := fn_st_mono n st tl hstep (by omega) le_rfl
  have eA0 : B1.a aComp x = st x := by rw [h1.2.1 aComp (by decide)]; exact hst x hx.le
  have eA1 : B1.a aComp (x + 1) = st (x + 1) := by rw [h1.2.1 aComp (by decide)]; exact hst (x + 1) hx
  have eD : B1.v vD = d := by rw [h1.1 vD (by decide)]; exact hD
  apply wp_seq_runs
  simp only [fn_b9p, seqs, wp, fA, fT, fI, fL, fK, vONE, ISt.setv_v, ISt.setv_a, Fin.reduceEq, if_true,
    if_false, Int.toNat_natCast] at hi ho ⊢
  rw [hi, Int.toNat_natCast, eA0, ho]
  have e1 : ((x : ℤ) + 1).toNat = x + 1 := by omega
  rw [e1, eA1]
  have hRK : R + 1 ≤ K := by unfold Room at hK; omega
  have hsx : st x ≤ st (x + 1) := by omega
  refine ⟨fn_win hK (by omega) (by push_cast; omega), by rw [abs_le]; constructor <;> omega,
    fn_win hK (by omega) (by push_cast; omega),
    by rw [abs_le]; constructor <;> push_cast <;> omega, c0, ?_⟩
  have elen : ((st (x + 1) : ℤ) - st x) = ((tl x).length : ℕ) := by rw [hx1]; push_cast; ring
  rw [elen]
  refine (fn_P9i_runs N R d x (fn_NG d ((List.range x).map tl)) (x - n : ℤ) (st x) (tl x).length
    (fn_FL d ((List.range x).map tl)) (tl x) B
    (((((B1.setv fA (st x)).setv fT ((x : ℤ) + 1)).setv fL (st (x + 1))).setv fL ((tl x).length)).setv fK 0)
    hK hNR hd hdR h3 (by omega)
    (by simpa [fK, fL, fA, fT, vD] using eD) (by simpa [fK, fL, fA, fT, vONE] using ho)
    (by simp [fK, fL]) (by simp [fK, fL, fA, fT]) (by simpa [fK, fL, fA, fT, fI] using hi)
    (by simpa [fK, fL, fA, fT, fC] using hc) (by simpa [fK, fL, fA, fT, fG] using h2) (by simp [fK])
    ?_ h4 ?_).mono le_rfl ?_
  · repeat (first | apply fn_Fr_setv _ _ (by decide))
    exact h1
  · intro t ht
    obtain ⟨j, hj, a, b⟩ := hord x hx t ht
    refine ⟨j, hj, ?_, ?_⟩
    · simp only [ISt.setv_a]; rw [h1.2.1 aCol (by decide)]; exact a
    · simp only [ISt.setv_a]; rw [h1.2.1 aRS (by decide)]; exact b
  intro B' hB'
  obtain ⟨g1, g2, g3, g4, g5, ⟨q, k', g6, g7, g8, g9⟩, g10, g11⟩ := hB'
  have hq : (tl x).length / d = q := by
    rw [g6, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt g7, Nat.zero_add]
  have eR : List.range (x + 1) = List.range x ++ [x] := List.range_succ
  have eNG : fn_NG d ((List.range (x + 1)).map tl) = fn_NG d ((List.range x).map tl) + q := by
    rw [eR, List.map_append, List.map_singleton, fn_NG_snoc, hq]
  have eFL : fn_FL d ((List.range (x + 1)).map tl) =
      fn_FL d ((List.range x).map tl) ++ (tl x).take (q * d) := by
    rw [eR, List.map_append, List.map_singleton, fn_FL_snoc, hq]
  have hlenFL := fn_FL_length d ((List.range x).map tl)
  refine ⟨⟨g1, by rw [g8, eNG], by rw [eNG, hx1, Nat.add_mul]; omega, fun s hs => ?_⟩, g4,
    g5, (g1.1 vONE (by decide)).trans hone⟩
  rw [eNG, Nat.add_mul] at hs
  rw [eFL]
  by_cases hs0 : s < fn_NG d ((List.range x).map tl) * d
  · rw [g10 s hs0, List.getD_append _ _ _ _ (by omega)]
  · have : s = fn_NG d ((List.range x).map tl) * d + (s - fn_NG d ((List.range x).map tl) * d) := by
      omega
    rw [this, g11 _ (by omega), List.getD_append_right _ _ _ _ (by omega), hlenFL]
    congr 1
    rw [Nat.add_sub_cancel_left]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
    rw [if_pos (by omega)]

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def fn_P8 : HS := hfor fI fC fN vONE (seqs [.aget fT aCol fI, .ite fT (seqs [.setc fT 0, .aset aCol fI fT]) .skip])

theorem fn_P8_runs {K : ℕ} (N R : ℕ) (B : ISt) (hN : B.v fN = N)
    (hone : B.v vONE = 1) (hK : Room K R) (hNR : N ≤ R) :
    IRuns K fn_P8 B (N * 100 + 10) (fun B' => Fr (scratchV 40) [aCol] B B' ∧
      ∀ s < N, B'.a aCol s = ((B.a aCol s).toNat : ℤ)) := by
  have hKN : N + 1 ≤ K := by unfold Room at hK; omega
  refine (fn_for fI fC fN (by decide) (by decide) (by decide) (by decide) (by decide) _ N
    (fun k B' => Fr (scratchV 40) [aCol] B B' ∧ ∀ s, B'.a aCol s =
      if s < k then ((B.a aCol s).toNat : ℤ) else B.a aCol s) B hN hone hKN
    (fun k B' w h => ⟨⟨fn_Fr_setv h.1 _ (by decide) w, h.2⟩, ⟨fn_Fr_setv h.1 _ (by decide) w, h.2⟩⟩)
    ⟨fn_Fr_refl _ _ _, fun s => by simp⟩ ?_).mono
    (by have : wcost (seqs [.aget fT aCol fI, .ite fT (seqs [.setc fT 0, .aset aCol fI fT]) .skip]) ≤ 90 := by
          decide
        nlinarith) (fun B' h => ⟨h.1, fun s hs => by rw [h.2 s, if_pos hs]⟩)
  intro k hk B1 hB hi ho
  have e := hB.2 k
  rw [if_neg (by omega)] at e
  simp only [seqs, wp, fT, fI, fC, vONE, aCol, ISt.setv_v, ISt.seta_v, ISt.setv_a, ISt.seta_a,
    Fin.reduceEq, if_true, if_false, false_and, true_and, Int.toNat_natCast] at hi ho e ⊢
  rw [hi, Int.toNat_natCast]
  refine ⟨fn_win hK (by omega) (by push_cast; omega), fun hneg => ⟨by simp, fn_win hK (by omega)
    (by push_cast; omega), ⟨?_, fun s => ?_⟩, trivial⟩, fun hnn => ⟨⟨?_, fun s => ?_⟩, trivial⟩⟩
  · repeat (first | apply fn_Fr_seta _ _ (by decide) | apply fn_Fr_setv _ _ (by decide))
    exact hB.1
  · have := hB.2 s
    simp only [aCol] at this
    by_cases hsk : s = k
    · subst hsk; simp only [if_true]; rw [if_pos (by omega)]; rw [e] at hneg; omega
    · rw [if_neg hsk, this]
      by_cases h1 : s < k
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]
  · repeat (first | apply fn_Fr_seta _ _ (by decide) | apply fn_Fr_setv _ _ (by decide))
    exact hB.1
  · have := hB.2 s
    simp only [aCol, ISt.setv_a] at this ⊢
    rw [this]
    by_cases hsk : s = k
    · subst hsk; rw [if_neg (by omega), if_pos (by omega), ← e]; rw [e] at hnn; omega
    · by_cases h1 : s < k
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]

section FnMath2

variable {n m : ℕ} {T H Cp : ℕ → ℕ} {thr : ℕ → Prop} {p p' : ℕ → ℕ}

open Classical in
theorem fn_card_pos {x : ℕ} (hx : x < n) (hp : p x = x) (hp' : p' x = x) :
    1 ≤ ((Finset.range n).filter (fun y => p y = y ∧ p' y = x)).card :=
  Finset.card_pos.mpr ⟨x, by simp [hx, hp, hp']⟩

open Classical in
theorem fn_D1_iff (hM : MergeMap n m T H Cp thr p p') {fl cn : ℕ → ℤ} {r x : ℕ} (hx : x < n)
    (hcn : cn x = ((Finset.range n).filter (fun y => p y = y ∧ p' y = x)).card)
    (hfl : p' x = x → (fl x = 0 ↔ SourceAt n m T H Cp thr p x)) :
    (fn_D1 p p' fl cn x ∧ p r ≠ x) ↔ UnchSrc n m T H Cp thr p p' r x := by
  unfold fn_D1 UnchSrc IsRep
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
    refine ⟨⟨hx, h1⟩, h2, fun hG => ?_, (hfl h2).1 h3, h5⟩
    have := (fn_genuine_iff hM hx h2).1 hG
    rw [hcn] at h4; omega
  · rintro ⟨⟨_, h1⟩, h2, h3, h4, h5⟩
    refine ⟨⟨h1, h2, (hfl h2).2 h4, ?_⟩, h5⟩
    have := fn_card_pos (p := p) (p' := p') hx h1 h2
    have h6 : ¬ 1 < ((Finset.range n).filter (fun y => p y = y ∧ p' y = x)).card :=
      fun h => h3 ((fn_genuine_iff hM hx h2).2 h)
    rw [hcn]; omega

open Classical in
theorem fn_D2_iff (hM : MergeMap n m T H Cp thr p p') {fl cn : ℕ → ℤ} {r x : ℕ} (hx : x < n)
    (hcn : cn x = ((Finset.range n).filter (fun y => p y = y ∧ p' y = x)).card)
    (hfl : p' x = x → (fl x = 0 ↔ SourceAt n m T H Cp thr p x)) :
    (fn_D2 p p' fl cn x ∧ p' r ≠ x) ↔ (x ∈ newSrc n m T H Cp thr p ∧ p' r ≠ x) := by
  rw [fn_mem_newSrc hM]
  unfold fn_D2
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
    refine ⟨⟨hx, h1, h2, (fn_genuine_iff hM hx h2).2 ?_, (hfl h2).1 h3⟩, h5⟩
    have := fn_card_pos (p := p) (p' := p') hx h1 h2
    rw [hcn] at h4; omega
  · rintro ⟨⟨_, h1, h2, h3, h4⟩, h5⟩
    refine ⟨⟨h1, h2, (hfl h2).2 h4, ?_⟩, h5⟩
    have := (fn_genuine_iff hM hx h2).1 h3
    rw [hcn]; omega

end FnMath2

theorem fn_greedy_mem {V : Finset ℕ} : ∀ {groups : List (Finset ℕ)} {gl : List ℕ},
    Greedy V groups gl → ∀ v ∈ gl, v ∈ V
  | _, [], _, v, hv => by simp at hv
  | groups, w :: rest, h, v, hv => by
    simp only [Greedy] at h
    rcases List.mem_cons.1 hv with e | hv
    · exact e ▸ h.1
    · exact fn_greedy_mem h.2.2.2 v hv

theorem fn_greedy_len {V : Finset ℕ} : ∀ {groups : List (Finset ℕ)} {gl : List ℕ},
    Greedy V groups gl → gl.length ≤ groups.length
  | _, [], _ => by simp
  | groups, w :: rest, h => by
    simp only [Greedy] at h
    have h1 := fn_greedy_len h.2.2.2
    have h2 : (groups.filter fun g => w ∉ g).length < groups.length := by
      rw [List.length_filter_lt_length_iff_exists]
      have h3 := h.2.1
      unfold uncoveredCount at h3
      obtain ⟨g, hg⟩ := List.exists_mem_of_length_pos h3
      rw [List.mem_filter] at hg
      exact ⟨g, hg.1, by simpa using hg.2⟩
    simp only [List.length_cons]; omega

theorem fn_filter_lt_succ (kf : ℕ → ℕ) (c : ℕ) (l : List ℕ) :
    (l.filter (fun i => kf i < c + 1)).length =
      (l.filter (fun i => kf i < c)).length + (l.filter (fun i => kf i = c)).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons]
    rcases lt_trichotomy (kf a) c with h | h | h
    · rw [if_pos (decide_eq_true (by omega)), if_pos (decide_eq_true h),
        if_neg (by simp only [decide_eq_true_eq]; omega)]
      simp only [List.length_cons]; omega
    · rw [if_pos (decide_eq_true (by omega)), if_neg (by simp only [decide_eq_true_eq]; omega),
        if_pos (decide_eq_true h)]
      simp only [List.length_cons]; omega
    · rw [if_neg (by simp only [decide_eq_true_eq]; omega), if_neg (by simp only [decide_eq_true_eq]; omega),
        if_neg (by simp only [decide_eq_true_eq]; omega)]
      exact ih

theorem fn_hord (N : ℕ) (kf g st : ℕ → ℕ) (col rs : ℕ → ℤ) (c : ℕ)
    (hcsr : (List.range' (st c) (st (c + 1) - st c)).map (fun j => (col j).toNat) =
      (List.range N).filter (fun i => kf i = c))
    (hrs : ∀ j < N, rs j = g j) :
    ∀ t < (((List.range N).filter (fun i => kf i = c)).map g).length, ∃ j < N,
      ((col (st c + t)).toNat : ℤ) = j ∧
      rs j = ((((List.range N).filter (fun i => kf i = c)).map g).getD t 0 : ℕ) := by
  intro t ht
  rw [List.length_map] at ht
  have hl : t < ((List.range' (st c) (st (c + 1) - st c)).map (fun j => (col j).toNat)).length := by
    rw [hcsr]; exact ht
  have e := List.getElem_of_eq hcsr hl
  rw [List.getElem_map, List.getElem_range', Nat.one_mul] at e
  have hmem := List.getElem_mem ht
  rw [List.mem_filter, List.mem_range] at hmem
  refine ⟨_, hmem.1, by rw [e], ?_⟩
  rw [hrs _ hmem.1, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact ht), List.getElem_map]

theorem fn_selOK (NR S : ℕ) (rc rw : ℕ → ℕ) (Uf : ℕ → Prop) [DecidablePred Uf] (σ : ℕ → ℕ)
    (hσ : ∀ j < (fn_sel rc Uf NR).length, σ j < (fn_sel rc Uf NR).length)
    (hnd : ((List.range (fn_sel rc Uf NR).length).map σ).Nodup)
    (hsort : ∀ j1 j2, j1 < j2 → j2 < (fn_sel rc Uf NR).length →
      fn_key rc rw S ((fn_sel rc Uf NR).getD (σ j1) 0) ≤
        fn_key rc rw S ((fn_sel rc Uf NR).getD (σ j2) 0)) :
    fn_SelOK NR rc rw Uf (fn_sel rc Uf NR) σ S where
  nd := List.Nodup.filter _ List.nodup_range
  mem := fun i => by simp [fn_sel]
  slt := hσ
  snd := hnd
  sorted := hsort

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def fn_ru (A : ISt) (i : ℕ) : ℕ := (A.a aRU i).toNat
def fn_rc (A : ISt) (i : ℕ) : ℕ := (A.a aRC i).toNat
def fn_rw (A : ISt) (i : ℕ) : ℕ := (A.a aRW i).toNat

def fn_G1 : HS := seqs [fn_P1, fn_P2, fn_P3, fn_P3r, fn_P4, fn_P5]

open Classical in

def fn_Post1 (n m d LN LD r : ℕ) (T H Cp : ℕ → ℕ) (A : ISt) (p p' : ℕ → ℕ) (NR : ℕ) (B : ISt) : Prop :=
  Fr (scratchV 40) [aCard, aX1, aX2, aEF, aET] A B ∧
    (∀ x < n, B.a aX2 x = if x ∈ newSrc n m T H Cp (thrOf LN LD d) p ∧ p' r ≠ x then 1 else 0) ∧
    B.v fN = (fn_sel (fn_rc A) (UnchSrc n m T H Cp (thrOf LN LD d) p p' r) NR).length ∧
    ∀ j < (fn_sel (fn_rc A) (UnchSrc n m T H Cp (thrOf LN LD d) p p' r) NR).length,
      B.a aET j = (fn_sel (fn_rc A) (UnchSrc n m T H Cp (thrOf LN LD d) p p' r) NR).getD j 0 ∧
      B.a aEF j = fn_key (fn_rc A) (fn_rw A) (∑ j ∈ Finset.range m, Cp j)
        ((fn_sel (fn_rc A) (UnchSrc n m T H Cp (thrOf LN LD d) p p' r) NR).getD j 0)

open Classical in
theorem fn_G1_runs {K : ℕ} (n m d LN LD r R : ℕ) (T H Cp : ℕ → ℕ) (A : ISt) (p p' : ℕ → ℕ) (NR : ℕ)
    (hAr : ArcsIn A n m d LN LD T H Cp) (hK : Room K R) (hnR : n ≤ R) (hmR : m ≤ R)
    (hKS : (n + 1) * (∑ j ∈ Finset.range m, Cp j + 1) ≤ K)
    (hr : A.v vR = r) (hrn : r < n) (hp : RepMap n p) (hp' : RepMap n p')
    (hM : MergeMap n m T H Cp (thrOf LN LD d) p p')
    (hPO : ∀ v < n, A.a aPO v = p v) (hPa : ∀ v < n, A.a aPart v = p' v)
    (hNR : A.v vNR = NR) (hNRm : NR ≤ m)
    (hRec : RecordsOK n m T H Cp p NR (fn_ru A) (fn_rc A) (fn_rw A))
    (hnn : ∀ i < NR, 0 ≤ A.a aRU i ∧ 0 ≤ A.a aRC i ∧ 0 ≤ A.a aRW i)
    (hFl : ∀ x < n, p' x = x → (A.a aFlag x = 0 ∨ A.a aFlag x = 1) ∧
      (A.a aFlag x = 0 ↔ SourceAt n m T H Cp (thrOf LN LD d) p x)) :
    IRuns K fn_G1 A (n * 1500 + m * 600 + 430) (fn_Post1 n m d LN LD r T H Cp A p p' NR) := by
  have hn := hAr.vn
  have hone := hAr.vone
  unfold fn_G1
  refine (IRuns.seqs_cons (c1 := n * 100 + 10) (c2 := n * 400 + 10 + (n * 1000 + 10 + (200 +
    (m * 100 + 100 + (NR * 500 + 100 + 0))))) (fn_P1_runs n R A hn hone hK hnR) ?_).mono
    (by nlinarith) (fun _ h => h)
  intro B1 ⟨F1, Z1⟩
  have hPO1 : ∀ v < n, B1.a aPO v = p v := by rw [F1.2.1 aPO (by decide)]; exact hPO
  have hPa1 : ∀ v < n, B1.a aPart v = p' v := by rw [F1.2.1 aPart (by decide)]; exact hPa
  refine IRuns.seqs_cons (c1 := n * 400 + 10)
    (fn_P2_runs n R p p' B1 (by rw [F1.1 vN (by decide)]; exact hn)
      (by rw [F1.1 vONE (by decide)]; exact hone) hK hnR hp' hp hPO1 hPa1 Z1) ?_
  intro B2 ⟨F2, Z2⟩
  have G2 : Fr (scratchV 40) [aCard] A B2 := fn_Fr_trans F1 F2
  have hFlA : ∀ v, B2.a aFlag v = A.a aFlag v := fun v => by rw [G2.2.1 aFlag (by decide)]
  have hCa : ∀ v < n, 0 ≤ B2.a aCard v ∧ B2.a aCard v ≤ n := fun v hv => by
    rw [Z2 v hv]
    have := (Finset.card_filter_le (Finset.range n) (fun y => p y = y ∧ p' y = v)).trans
      (by simp : (Finset.range n).card ≤ n)
    constructor <;> omega
  have hFl3 : ∀ v < n, p' v = v → 0 ≤ B2.a aFlag v ∧ B2.a aFlag v ≤ 1 := fun v hv hv' => by
    rw [hFlA]; rcases (hFl v hv hv').1 with h | h <;> rw [h] <;> norm_num
  refine IRuns.seqs_cons (c1 := n * 1000 + 10)
    (fn_P3_runs n R p p' B2 (by rw [G2.1 vN (by decide)]; exact hn)
      (by rw [G2.1 vONE (by decide)]; exact hone) hK hnR hp' hp
      (by rw [G2.2.1 aPO (by decide)]; exact hPO) (by rw [G2.2.1 aPart (by decide)]; exact hPa)
      hCa hFl3) ?_
  intro B3 ⟨F3, X3⟩
  have G3 : Fr (scratchV 40) [aCard, aX1, aX2] A B3 :=
    fn_Fr_trans (fn_Fr_mono G2 (fun _ h => h) (by decide)) (fn_Fr_mono F3 (fun _ h => h) (by decide))
  refine IRuns.seqs_cons (c1 := 200)
    (fn_P3r_runs n R r p p' B3 hK hnR hp' hp (by rw [G3.1 vR (by decide)]; exact hr) hrn
      (by rw [G3.2.1 aPO (by decide)]; exact hPO) (by rw [G3.2.1 aPart (by decide)]; exact hPa)
      (fn_D1 p p' (B2.a aFlag) (B2.a aCard)) (fn_D2 p p' (B2.a aFlag) (B2.a aCard))
      (fun x hx => (X3 x hx).1) (fun x hx => (X3 x hx).2)) ?_
  intro B4 ⟨F4, Y1, Y2⟩
  have G4 : Fr (scratchV 40) [aCard, aX1, aX2] A B4 :=
    fn_Fr_trans G3 (fn_Fr_mono F4 (fun _ h => h) (by decide))
  refine IRuns.seqs_cons (c1 := m * 100 + 100)
    (fn_P4_runs m R Cp B4 (by rw [G4.1 vM (by decide)]; exact hAr.vm)
      (by rw [G4.1 vONE (by decide)]; exact hone) hK hmR
      (fun j hj => by rw [G4.2.1 aC (by decide)]; exact (hAr.arcs j hj).2.2.1) (by nlinarith)) ?_
  intro B5 ⟨F5, S5, S15⟩
  have G5 : Fr (scratchV 40) [aCard, aX1, aX2] A B5 :=
    fn_Fr_trans G4 (fn_Fr_mono F5 (fun _ h => h) (by decide))
  have hFlv : ∀ x < n, p' x = x → (B2.a aFlag x = 0 ↔ SourceAt n m T H Cp (thrOf LN LD d) p x) :=
    fun x hx hx' => by rw [hFlA]; exact (hFl x hx hx').2
  have hX15 : ∀ c < n, B5.a aX1 c = if UnchSrc n m T H Cp (thrOf LN LD d) p p' r c then 1 else 0 :=
    fun c hc => by
      rw [F5.2.1 aX1 (by decide), Y1 c hc]
      exact if_congr (fn_D1_iff hM hc (Z2 c hc) (hFlv c hc)) rfl rfl
  have hRC5 : ∀ i < NR, B5.a aRC i = fn_rc A i ∧ fn_rc A i < n := fun i hi => by
    rw [G5.2.1 aRC (by decide)]
    exact ⟨(Int.toNat_of_nonneg (hnn i hi).2.1).symm, (fn_rec_facts hRec hi).2.1.1⟩
  have hRW5 : ∀ i < NR, B5.a aRW i = fn_rw A i ∧ fn_rw A i ≤ ∑ j ∈ Finset.range m, Cp j :=
    fun i hi => by
      rw [G5.2.1 aRW (by decide)]
      exact ⟨(Int.toNat_of_nonneg (hnn i hi).2.2).symm, by rw [hRec.2.1 i hi]; exact fn_wsum_le _ _ _⟩
  refine IRuns.seqs_cons (c1 := NR * 500 + 100) (c2 := 0)
    (fn_P5_runs n NR R (∑ j ∈ Finset.range m, Cp j) (fn_rc A) (fn_rw A)
      (UnchSrc n m T H Cp (thrOf LN LD d) p p' r) B5 (by rw [G5.1 vNR (by decide)]; exact hNR)
      (by rw [G5.1 vONE (by decide)]; exact hone) hK hnR (by omega) hKS hRC5 hRW5 hX15 S5 S15) ?_
  intro B6 ⟨F6, _, _, _, N6, E6⟩
  refine (IRuns.seqs_nil _).mono le_rfl (fun _ e => e ▸ ⟨?_, fun x hx => ?_, N6, E6⟩)
  · exact fn_Fr_trans (fn_Fr_mono G5 (fun _ h => h) (by decide)) (fn_Fr_mono F6 (fun _ h => h) (by decide))
  · rw [F6.2.1 aX2 (by decide), F5.2.1 aX2 (by decide), Y2 x hx]
    exact if_congr (fn_D2_iff hM hx (Z2 x hx) (hFlv x hx)) rfl rfl

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def fn_G2 (csr : Fin NA → Fin NA → Fin NA → Fin NA → Fin NV → Fin NV → HS)
    (sort : Fin NA → Fin NA → Fin NA → Fin NA → Fin NV → HS)
    (greedy : Fin NA → Fin NA → Fin NA → Fin NA → Fin NA → Fin NA → Fin NA → Fin NV → Fin NV → Fin NV → HS) :
    HS :=
  seqs [sort aEF aEW aQS aQA fN, fn_P7, csr aRA aComp aCol aStk fN vN, fn_P8, fn_P9, fn_P10,
    greedy aPtr aFin aAcc aTch aTmp aEF aET fG vD fCnt]

def fn_arrs2 : List (Fin NA) :=
  [aEW, aQS, aQA, aRS, aRA, aComp, aCol, aStk, aFin, aPtr, aAcc, aTch, aTmp, aEF, aET]

open Classical in
def fn_Post2 (n m d LN LD r : ℕ) (T H Cp : ℕ → ℕ) (p p' : ℕ → ℕ) (B0 B : ISt) : Prop :=
  Fr (scratchV 40) fn_arrs2 B0 B ∧
    ∃ (tl : ℕ → List ℕ) (gl : List ℕ),
      (∀ x ∈ (List.range n).filter (fun x => UnchSrc n m T H Cp (thrOf LN LD d) p p' r x),
        SortedTl n m T H Cp p x (tl x)) ∧
      Greedy (Finset.range n) (((List.range n).filter
        (fun x => UnchSrc n m T H Cp (thrOf LN LD d) p p' r x)).flatMap (fun x => fullGroups d (tl x))) gl ∧
      B.v fCnt = gl.length ∧ (∀ k < gl.length, B.a aAcc k = gl.getD k 0) ∧ gl.length ≤ m

set_option maxHeartbeats 1000000 in
open Classical in
theorem fn_G2_runs {K : ℕ} (csr : Fin NA → Fin NA → Fin NA → Fin NA → Fin NV → Fin NV → HS)
    (sort : Fin NA → Fin NA → Fin NA → Fin NA → Fin NV → HS)
    (greedy : Fin NA → Fin NA → Fin NA → Fin NA → Fin NA → Fin NA → Fin NA → Fin NV → Fin NV → Fin NV → HS)
    (hc : CSRSpec csr) (hs : SortSpec sort) (hg : GreedySpec greedy)
    (n m d LN LD r R : ℕ) (T H Cp : ℕ → ℕ) (A B0 : ISt) (p p' : ℕ → ℕ) (NR : ℕ)
    (hAr : ArcsIn A n m d LN LD T H Cp) (hK : Room K R) (hR8 : 4 * (n + m) + 8 ≤ R) (hd : 1 ≤ d)
    (hdn : d ≤ n) (hRm : Room K (2 * m + n * (∑ j ∈ Finset.range m, Cp j + 1) + 4))
    (hNRm : NR ≤ m) (hRec : RecordsOK n m T H Cp p NR (fn_ru A) (fn_rc A) (fn_rw A))
    (hnn : ∀ i < NR, 0 ≤ A.a aRU i ∧ 0 ≤ A.a aRC i ∧ 0 ≤ A.a aRW i)
    (hB0 : fn_Post1 n m d LN LD r T H Cp A p p' NR B0) :
    IRuns K (fn_G2 csr sort greedy) B0 (1000 * (m + 1) * (Nat.size (n + m) + 1) + 7000 * (n + m + 1))
      (fn_Post2 n m d LN LD r T H Cp p p' B0) := by
  obtain ⟨G0, _, N0, E0⟩ := hB0
  set S := ∑ j ∈ Finset.range m, Cp j with hSdef
  set Uf := UnchSrc n m T H Cp (thrOf LN LD d) p p' r with hUf
  set sel := fn_sel (fn_rc A) Uf NR with hsel
  set N := sel.length with hNdef
  have hNNR : N ≤ NR := fn_sel_length_le _ _ _
  have hselm : ∀ i ∈ sel, i < NR ∧ Uf (fn_rc A i) := fun i hi => by
    simpa [sel, fn_sel] using hi
  have hgetD : ∀ j < N, sel.getD j 0 < NR ∧ Uf (fn_rc A (sel.getD j 0)) := fun j hj => by
    rw [List.getD_eq_getElem _ _ hj]; exact hselm _ (List.getElem_mem hj)
  have hrcn : ∀ i < NR, fn_rc A i < n := fun i hi => (fn_rec_facts hRec hi).2.1.1
  have hrwS : ∀ i < NR, fn_rw A i ≤ S := fun i hi => by rw [hRec.2.1 i hi]; exact fn_wsum_le _ _ _
  have hn0 : B0.v vN = n := by rw [G0.1 vN (by decide)]; exact hAr.vn
  have hone0 : B0.v vONE = 1 := by rw [G0.1 vONE (by decide)]; exact hAr.vone
  have hD0 : B0.v vD = d := by rw [G0.1 vD (by decide)]; exact hAr.vd
  have hRU0 : ∀ i < NR, B0.a aRU i = fn_ru A i := fun i hi => by
    rw [G0.2.1 aRU (by decide)]; exact (Int.toNat_of_nonneg (hnn i hi).1).symm
  have hRC0 : ∀ i < NR, B0.a aRC i = fn_rc A i := fun i hi => by
    rw [G0.2.1 aRC (by decide)]; exact (Int.toNat_of_nonneg (hnn i hi).2.1).symm
  have hsz : Nat.size N ≤ Nat.size (n + m) := Nat.size_le_size (by omega)
  have hkey : ∀ j < N, fn_key (fn_rc A) (fn_rw A) S (sel.getD j 0) < n * (S + 1) := by
    intro j hj
    have := hrcn _ (hgetD j hj).1
    unfold fn_key
    have : fn_rc A (sel.getD j 0) * (S + 1) + (S - fn_rw A (sel.getD j 0)) <
        (fn_rc A (sel.getD j 0) + 1) * (S + 1) := by
      rw [Nat.add_mul]; omega
    exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ (by omega))
  unfold fn_G2
  refine (IRuns.seqs_cons (c1 := 1000 * (N + 1) * (Nat.size N + 1)) (c2 := N * 300 + 10 +
    (500 * (N + n + 1) + (N * 100 + 10 + ((n + N + 1) * 600 + (m * 100 + 10 +
    (5000 * (n + m + 1) + 0)))))) (hs K aEF aEW aQS aQA fN (by decide) (by decide) B0 N (n * (S + 1))
      (fun j => fn_key (fn_rc A) (fn_rw A) S (sel.getD j 0)) N0 hone0 (fun j hj => ⟨(E0 j hj).2, hkey j hj⟩)
      (by unfold Room at hRm ⊢; omega)) ?_).mono ?_ (fun _ h => h)
  swap
  · have h1 : 1000 * (N + 1) * (Nat.size N + 1) ≤ 1000 * (m + 1) * (Nat.size (n + m) + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  intro B1 ⟨F1, σ, hσ1, hσ2, hσ3⟩
  have hSel : fn_SelOK NR (fn_rc A) (fn_rw A) Uf sel σ S :=
    fn_selOK NR S _ _ Uf σ (fun j hj => (hσ1 j hj).2) hσ2 (fun j1 j2 h12 h2 => hσ3 j1 j2 h12 h2)
  refine IRuns.seqs_cons (c1 := N * 300 + 10)
    (fn_P7_runs N NR R sel σ (fn_ru A) (fn_rc A) B1 (by rw [F1.1 fN (by decide)]; exact N0)
      (by rw [F1.1 vONE (by decide)]; exact hone0) hK (by omega) (by omega)
      (fun t ht => ⟨by rw [F1.2.1 aET (by decide)]; exact (E0 t ht).1, (hgetD t ht).1⟩)
      (fun j hj => hσ1 j hj) (fun i hi => by rw [F1.2.1 aRU (by decide)]; exact hRU0 i hi)
      (fun i hi => by rw [F1.2.1 aRC (by decide)]; exact hRC0 i hi)) ?_
  intro B2 ⟨F2, R2⟩
  have hkf2 : ∀ j < N, fn_rc A (fn_e sel σ j) < n := fun j hj =>
    hrcn _ ((hSel.mem _).1 (fn_e_mem hSel hj)).1
  have hnS : n ≤ n * (S + 1) := Nat.le_mul_of_pos_right _ (by omega)
  refine IRuns.seqs_cons (c1 := 500 * (N + n + 1))
    (hc K aRA aComp aCol aStk fN vN (by decide) (by decide) (by decide) B2 N n
      (fun j => fn_rc A (fn_e sel σ j))
      (by rw [F2.1 fN (by decide), F1.1 fN (by decide)]; exact N0)
      (by rw [F2.1 vN (by decide), F1.1 vN (by decide)]; exact hn0)
      (by rw [F2.1 vONE (by decide), F1.1 vONE (by decide)]; exact hone0)
      (fun i hi => ⟨(R2 i hi).2, hkf2 i hi⟩) (by unfold Room at hRm ⊢; omega)) ?_
  intro B3 ⟨F3, C3a, C3b⟩
  refine IRuns.seqs_cons (c1 := N * 100 + 10)
    (fn_P8_runs N R B3 (by rw [F3.1 fN (by decide), F2.1 fN (by decide), F1.1 fN (by decide)]; exact N0)
      (by rw [F3.1 vONE (by decide), F2.1 vONE (by decide), F1.1 vONE (by decide)]; exact hone0)
      hK (by omega)) ?_
  intro B4 ⟨F4, C4⟩
  have G4 : Fr (scratchV 40) [aEW, aQS, aQA, aRS, aRA, aComp, aCol, aStk] B0 B4 :=
    fn_Fr_trans (fn_Fr_mono F1 (by decide) (by decide)) (fn_Fr_trans (fn_Fr_mono F2 (by decide) (by decide))
      (fn_Fr_trans (fn_Fr_mono F3 (by decide) (by decide)) (fn_Fr_mono F4 (by decide) (by decide))))
  set kf2 : ℕ → ℕ := fun j => fn_rc A (fn_e sel σ j) with hkf2def
  set st : ℕ → ℕ := fun c => ((List.range N).filter (fun i => kf2 i < c)).length with hstdef
  set tl : ℕ → List ℕ := fn_tl (fn_ru A) (fn_rc A) sel σ with htldef
  have htlen : ∀ c, (tl c).length = ((List.range N).filter (fun i => kf2 i = c)).length := by
    intro c; simp only [tl, fn_tl, List.length_map]; rfl
  have hstep : ∀ c < n, st (c + 1) = st c + (tl c).length := by
    intro c _; rw [htlen]; exact fn_filter_lt_succ kf2 c (List.range N)
  have hstN : st n ≤ N := (List.length_filter_le _ _).trans (by simp)
  have hst3 : ∀ c ≤ n, B3.a aComp c = st c := fun c hc => C3a c hc
  have hord : ∀ c < n, ∀ t < (tl c).length, ∃ j < N, B4.a aCol (st c + t) = j ∧
      B4.a aRS j = (tl c).getD t 0 := by
    intro c hc t ht
    have hcsr := C3b c hc
    rw [hst3 c hc.le, hst3 (c + 1) hc, Int.toNat_natCast, Int.toNat_natCast] at hcsr
    obtain ⟨j, hj, e1, e2⟩ := fn_hord N kf2 (fun j => fn_ru A (fn_e sel σ j)) st (B3.a aCol) (B2.a aRS) c
      hcsr (fun j hj => (R2 j hj).1) t ht
    have hb : st c + t < N := by
      have := hstep c hc
      have := fn_st_mono n st tl hstep (a := c + 1) (b := n) (by omega) le_rfl
      omega
    refine ⟨j, hj, by rw [C4 _ hb, e1], ?_⟩
    rw [F4.2.1 aRS (by decide), F3.2.1 aRS (by decide)]
    exact e2
  refine IRuns.seqs_cons (c1 := (n + N + 1) * 600)
    (fn_P9_runs n N R d st tl B4 (by rw [G4.1 vN (by decide)]; exact hn0)
      (by rw [G4.1 vONE (by decide)]; exact hone0) (by rw [G4.1 vD (by decide)]; exact hD0) hd
      (by omega) hK (by omega) (by omega) (fun c hc => by rw [F4.2.1 aComp (by decide)]; exact hst3 c hc)
      hstep hstN hord) ?_
  intro B5 ⟨F5, G5, NG5, FL5⟩
  set ls : List (List ℕ) := (List.range n).map tl with hlsdef
  set M := fn_NG d ls with hMdef
  set FL := fn_FL d ls with hFLdef
  have hMd : M * d ≤ m := by omega
  have hMM : M ≤ M * d := Nat.le_mul_of_pos_right _ (by omega)
  have G5' : Fr (scratchV 40) [aEW, aQS, aQA, aRS, aRA, aComp, aCol, aStk, aFin] B0 B5 :=
    fn_Fr_trans (fn_Fr_mono G4 (fun _ h => h) (by decide)) (fn_Fr_mono F5 (fun _ h => h) (by decide))
  refine IRuns.seqs_cons (c1 := m * 100 + 10)
    ((fn_P10_runs M d R B5 G5 (by rw [G5'.1 vD (by decide)]; exact hD0)
      (by rw [G5'.1 vONE (by decide)]; exact hone0) hK (by omega) (by omega)).mono
      (by nlinarith) (fun _ h => h)) ?_
  intro B6 ⟨F6, P6⟩
  have hFLlen : FL.length = M * d := fn_FL_length d ls
  have hgm : ∀ k < M * d, B6.a aFin k = FL.getD k 0 ∧ FL.getD k 0 < n := by
    intro k hk
    refine ⟨by rw [F6.2.1 aFin (by decide)]; exact FL5 k hk, ?_⟩
    rw [List.getD_eq_getElem _ _ (by omega)]
    obtain ⟨l, hl, hu⟩ := fn_FL_mem (List.getElem_mem (l := FL) (by omega : k < FL.length))
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hl
    exact fn_tl_lt hSel hRec hu
  have hdist := fn_FL_distinct (d := d) ls (fun l hl => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hl
    exact fn_tl_nodup hSel hRec.1 x)
  refine IRuns.seqs_cons (c1 := 5000 * (n + m + 1)) (c2 := 0)
    ((hg K aPtr aFin aAcc aTch aTmp aEF aET fG vD fCnt (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) B6 n M d (fun g => g * d) (fun k => FL.getD k 0)
      (by rw [F6.1 vN (by decide), G5'.1 vN (by decide)]; exact hn0)
      (by rw [F6.1 fG (by decide)]; exact G5)
      (by rw [F6.1 vD (by decide), G5'.1 vD (by decide)]; exact hD0) hd
      (by rw [F6.1 vONE (by decide), G5'.1 vONE (by decide)]; exact hone0)
      (fun g hg => ⟨P6 g hg, by
        have : (g + 1) * d ≤ M * d := Nat.mul_le_mul_right _ hg
        rw [Nat.add_mul, Nat.one_mul] at this; exact this⟩)
      hgm hdist (by unfold Room at hK ⊢; omega)).mono (by nlinarith) (fun _ h => h)) ?_
  intro B7 ⟨F7, gl, c7, acc7, gr7⟩
  refine (IRuns.seqs_nil _).mono le_rfl (fun _ e => e ▸ ⟨?_, tl, gl, ?_, ?_, c7, acc7, ?_⟩)
  · exact fn_Fr_trans (fn_Fr_mono G5' (fun _ h => h) (by decide)) (fn_Fr_trans
      (fn_Fr_mono F6 (by decide) (by decide)) (fn_Fr_mono F7 (by decide) (by decide)))
  · intro x hx
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hx
    exact fn_tl_sorted hSel hRec hrwS hx.2 hx.2.1
  · have eG : (List.range M).map (fun g => ((List.range d).map (fun k => FL.getD (g * d + k) 0)).toFinset) =
        ((List.range n).filter (fun x => Uf x)).flatMap (fun x => fullGroups d (tl x)) := by
      rw [fn_flatMap_filter _ _ _ (fun x _ hnx => by rw [htldef, fn_tl_nil (ru := fn_ru A) hSel hnx]; simp [fullGroups])]
      have := fn_chunks_flat (d := d) ls
      unfold fn_chunks at this
      rw [this, hlsdef, List.flatMap_map]
    rw [← eG]; exact gr7
  · have := fn_greedy_len gr7
    simp only [List.length_map, List.length_range] at this
    omega

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem fn_ite_congr {P Q : Prop} {i1 : Decidable P} {i2 : Decidable Q} (h : P ↔ Q) (a b : ℤ) :
    @ite ℤ P i1 a b = @ite ℤ Q i2 a b := if_congr h rfl rfl

def fn_G3 : HS := seqs [fn_P12a, fn_P12b, fn_P13, fn_P14]

open Classical in
def fn_Post3 (n m d LN LD r : ℕ) (T H Cp : ℕ → ℕ) (A : ISt) (p p' : ℕ → ℕ) (gl : List ℕ)
    (B2 B : ISt) : Prop :=
  Fr (scratchV 40) [aX3, aGP] B2 B ∧
    (∀ v < n, ¬ (p' v = v) → B.a aGP v = A.a aGP v) ∧
    (∀ q < n, p' q = q →
      (SourceAt n m T H Cp (thrOf LN LD d) p q → B.a aGP q = n) ∧
      (¬ SourceAt n m T H Cp (thrOf LN LD d) p q → ∃ u < n, B.a aGP q = u ∧ ∃ a c, IsRep n p a ∧
        IsRep n p c ∧ p u = a ∧ p' a ≠ q ∧ p' c = q ∧ thrOf LN LD d (wsum m T H Cp p u c))) ∧
    ∀ v < n, B.a aPr v =
      if (v ∈ newSrc n m T H Cp (thrOf LN LD d) p ∧ p' r ≠ v) ∨ (v ∈ gl ∧ v ≠ r) then 1 else 0

set_option maxHeartbeats 1000000 in
open Classical in
theorem fn_G3_runs {K : ℕ} (n m d LN LD r R : ℕ) (T H Cp : ℕ → ℕ) (A B2 : ISt) (p p' : ℕ → ℕ)
    (NR : ℕ) (gl : List ℕ)
    (hAr : ArcsIn A n m d LN LD T H Cp) (hK : Room K R) (hnR : n ≤ R) (hmR : m ≤ R)
    (hTS : LN + 4 * d * LD * (∑ j ∈ Finset.range m, Cp j) ≤ K)
    (hr : A.v vR = r) (hrn : r < n) (hp : RepMap n p) (hp' : RepMap n p')
    (hM : MergeMap n m T H Cp (thrOf LN LD d) p p')
    (hPO : ∀ v < n, A.a aPO v = p v) (hPa : ∀ v < n, A.a aPart v = p' v)
    (hNR : A.v vNR = NR) (hNRm : NR ≤ m)
    (hRec : RecordsOK n m T H Cp p NR (fn_ru A) (fn_rc A) (fn_rw A))
    (hnn : ∀ i < NR, 0 ≤ A.a aRU i ∧ 0 ≤ A.a aRC i ∧ 0 ≤ A.a aRW i)
    (hFl : ∀ x < n, p' x = x → (A.a aFlag x = 0 ∨ A.a aFlag x = 1) ∧
      (A.a aFlag x = 0 ↔ SourceAt n m T H Cp (thrOf LN LD d) p x))
    (hF : Fr (scratchV 40) ([aCard, aX1, aX2, aEF, aET] ++ fn_arrs2) A B2)
    (hX2 : ∀ x < n, B2.a aX2 x = if x ∈ newSrc n m T H Cp (thrOf LN LD d) p ∧ p' r ≠ x then 1 else 0)
    (hc : B2.v fCnt = gl.length) (hAcc : ∀ k < gl.length, B2.a aAcc k = gl.getD k 0)
    (hgl : ∀ v ∈ gl, v < n) (hglm : gl.length ≤ m) :
    IRuns K fn_G3 B2 (n * 400 + m * 800 + 40) (fn_Post3 n m d LN LD r T H Cp A p p' gl B2) := by
  have hn2 : B2.v vN = n := by rw [hF.1 vN (by decide)]; exact hAr.vn
  have hone2 : B2.v vONE = 1 := by rw [hF.1 vONE (by decide)]; exact hAr.vone
  unfold fn_G3
  refine (IRuns.seqs_cons (c1 := n * 100 + 10) (c2 := m * 200 + 10 + (n * 300 + 10 + (m * 600 + 10 + 0)))
    (fn_P12a_runs n R B2 hn2 hone2 hK hnR) ?_).mono (by nlinarith) (fun _ h => h)
  intro B3 ⟨F3, X3⟩
  refine IRuns.seqs_cons (c1 := m * 200 + 10)
    ((fn_P12b_runs n R r gl (fun v => v ∈ newSrc n m T H Cp (thrOf LN LD d) p ∧ p' r ≠ v) B3
      (by rw [F3.1 fCnt (by decide)]; exact hc) (by rw [F3.1 vR (by decide), hF.1 vR (by decide)]; exact hr)
      hrn (by rw [F3.1 vONE (by decide)]; exact hone2) hK hnR (by omega)
      (fun k hk => by rw [F3.2.1 aAcc (by decide)]; exact hAcc k hk) hgl
      (fun v hv => by rw [X3 v hv, hX2 v hv]; exact fn_ite_congr Iff.rfl _ _)).mono (by nlinarith) (fun _ h => h)) ?_
  intro B4 ⟨F4, X4⟩
  have G4 : Fr (scratchV 40) ([aCard, aX1, aX2, aEF, aET] ++ fn_arrs2 ++ [aX3]) A B4 :=
    fn_Fr_trans (fn_Fr_mono hF (fun _ h => h) (by decide))
      (fn_Fr_trans (fn_Fr_mono F3 (by decide) (by decide)) (fn_Fr_mono F4 (by decide) (by decide)))
  refine IRuns.seqs_cons (c1 := n * 300 + 10)
    (fn_P13_runs n R p' B4 (by rw [G4.1 vN (by decide)]; exact hAr.vn)
      (by rw [G4.1 vONE (by decide)]; exact hAr.vone) hK hnR hp'
      (by rw [G4.2.1 aPart (by decide)]; exact hPa)
      (fun v hv hv' => by
        rw [G4.2.1 aFlag (by decide)]
        rcases (hFl v hv hv').1 with h | h <;> rw [h] <;> norm_num)) ?_
  intro B5 ⟨F5, P5⟩
  have G5 : Fr (scratchV 40) ([aCard, aX1, aX2, aEF, aET] ++ fn_arrs2 ++ [aX3, aGP]) A B5 :=
    fn_Fr_trans (fn_Fr_mono G4 (fun _ h => h) (by decide)) (fn_Fr_mono F5 (fun _ h => h) (by decide))
  have hrcn : ∀ i < NR, fn_rc A i < n := fun i hi => (fn_rec_facts hRec hi).2.1.1
  have hrun : ∀ i < NR, fn_ru A i < n := fun i hi => (fn_rec_facts hRec hi).1
  have hrwS : ∀ i < NR, fn_rw A i ≤ ∑ j ∈ Finset.range m, Cp j := fun i hi => by
    rw [hRec.2.1 i hi]; exact fn_wsum_le _ _ _
  refine IRuns.seqs_cons (c1 := m * 600 + 10) (c2 := 0)
    ((fn_P14_runs n NR R (∑ j ∈ Finset.range m, Cp j) LN (4 * d * LD) p p' (fn_ru A) (fn_rc A) (fn_rw A) B5
      (by rw [G5.1 vNR (by decide)]; exact hNR) (by rw [G5.1 vONE (by decide)]; exact hAr.vone) hK hnR
      (by omega) (by rw [G5.1 vTH (by decide), hAr.vth]; push_cast; ring)
      (by rw [G5.1 vLN (by decide)]; exact hAr.vln) hTS hp hp'
      (by rw [G5.2.1 aPO (by decide)]; exact hPO) (by rw [G5.2.1 aPart (by decide)]; exact hPa)
      (fun i hi => ⟨by rw [G5.2.1 aRU (by decide)]; exact (Int.toNat_of_nonneg (hnn i hi).1).symm, hrun i hi⟩)
      (fun i hi => ⟨by rw [G5.2.1 aRC (by decide)]; exact (Int.toNat_of_nonneg (hnn i hi).2.1).symm,
        hrcn i hi⟩)
      (fun i hi => ⟨by rw [G5.2.1 aRW (by decide)]; exact (Int.toNat_of_nonneg (hnn i hi).2.2).symm,
        hrwS i hi⟩)).mono (by nlinarith) (fun _ h => h)) ?_
  intro B6 ⟨F6, P6⟩
  have hthr : ∀ i, fn_cond p p' (fn_ru A) (fn_rc A) (fn_rw A) LN (4 * d * LD) i →
      thrOf LN LD d (fn_rw A i) := fun i h => by
    have := h.2; unfold thrOf; push_cast at this ⊢; exact this
  have hGP4 : ∀ v, B4.a aGP v = A.a aGP v := fun v => by rw [G4.2.1 aGP (by decide)]
  have hFl4 : ∀ v, B4.a aFlag v = A.a aFlag v := fun v => by rw [G4.2.1 aFlag (by decide)]
  refine (IRuns.seqs_nil _).mono le_rfl (fun _ e => e ▸ ⟨?_, fun v hv hv' => ?_, fun q hq hqq => ?_,
    fun v hv => ?_⟩)
  · exact fn_Fr_trans (fn_Fr_mono F3 (by decide) (by decide)) (fn_Fr_trans
      (fn_Fr_mono F4 (by decide) (by decide)) (fn_Fr_trans (fn_Fr_mono F5 (by decide) (by decide))
        (fn_Fr_mono F6 (by decide) (by decide))))
  · rcases P6 v with ⟨e1, _⟩ | ⟨i, hi, _, e2, _⟩
    · rw [e1, P5 v hv, if_neg (fun h => hv' h.1), hGP4]
    · exact absurd (by rw [← e2]; exact (hp' _ (hrcn i hi)).2) hv'
  · refine ⟨fun hS => ?_, fun hS => ?_⟩
    · rcases P6 q with ⟨e1, _⟩ | ⟨i, hi, hci, e2, _⟩
      · rw [e1, P5 q hq, if_pos ⟨hqq, by rw [hFl4]; exact (hFl q hq hqq).2.2 hS⟩]
      · exact (fn_source_no_rec hp hp' hM hRec hi hci.1 (hthr i hci) (by rw [e2]; exact hS)).elim
    · rcases P6 q with ⟨_, e1⟩ | ⟨i, hi, hci, e2, e3⟩
      · obtain ⟨i, hi, h1, h2, h3⟩ := fn_parent_exists hM (fun w h => fn_thrOf_pos h) hRec hq hqq hS
        exact (e1 i hi ⟨by rw [h1]; exact h2, by unfold thrOf at h3; push_cast at h3 ⊢; exact h3⟩ h1).elim
      · obtain ⟨hu, a, c, ha, hc', hpa, hpa', hpc, hth⟩ := fn_witness hp hRec hi hci.1 (hthr i hci)
        rw [e2] at hpa' hpc
        exact ⟨fn_ru A i, hu, e3, a, c, ha, hc', hpa, hpa', hpc, hth⟩
  · show B6.a aX3 v = _
    rw [F6.2.1 aX3 (by decide), F5.2.1 aX3 (by decide), X4 v hv]
    exact fn_ite_congr Iff.rfl _ _

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

open Classical in

def FinalSpec' (fin : HS) : Prop :=
  ∀ (K n m d LN LD r : ℕ) (T H Cp : ℕ → ℕ) (A : ISt) (p p' : ℕ → ℕ) (NR : ℕ),
    ArcsIn A n m d LN LD T H Cp → RoundRoom K n m d LN LD Cp →
    Room K (2 * m + n * (∑ j ∈ Finset.range m, Cp j + 1) + 4) → d ≤ n → 1 ≤ d → 2 ≤ n →
    A.v vR = r → r < n →
    RepMap n p → RepMap n p' → MergeMap n m T H Cp (thrOf LN LD d) p p' →
    (∀ v < n, A.a aPO v = p v) → (∀ v < n, A.a aPart v = p' v) →
    A.v vNR = NR → NR ≤ m →
    RecordsOK n m T H Cp p NR (fun i => (A.a aRU i).toNat) (fun i => (A.a aRC i).toNat)
      (fun i => (A.a aRW i).toNat) → (∀ i < NR, 0 ≤ A.a aRU i ∧ 0 ≤ A.a aRC i ∧ 0 ≤ A.a aRW i) →
    (∀ x < n, p' x = x → (A.a aFlag x = 0 ∨ A.a aFlag x = 1) ∧
      (A.a aFlag x = 0 ↔ SourceAt n m T H Cp (thrOf LN LD d) p x)) →
    IRuns K fin A (10000 * (n + m + 1) * (Nat.size (n + m) + 1))
      (fun B => Fr (scratchV 40) (roundArrs.filter (fun t => t ≠ aPart ∧ t ≠ aPO)) A B ∧
        (∀ v < n, ¬ (p' v = v) → B.a aGP v = A.a aGP v) ∧
        ∃ (tl : ℕ → List ℕ) (gl : List ℕ),
          let thr := thrOf LN LD d
          let U : List ℕ := (List.range n).filter (fun x => UnchSrc n m T H Cp thr p p' r x)
          (∀ x ∈ U, SortedTl n m T H Cp p x (tl x)) ∧
          Greedy (Finset.range n) (U.flatMap (fun x => fullGroups d (tl x))) gl ∧
          (∀ q < n, p' q = q →
            (SourceAt n m T H Cp thr p q → B.a aGP q = n) ∧
            (¬ SourceAt n m T H Cp thr p q → ∃ u < n, B.a aGP q = u ∧ ∃ a c, IsRep n p a ∧
              IsRep n p c ∧ p u = a ∧ p' a ≠ q ∧ p' c = q ∧ thr (wsum m T H Cp p u c))) ∧
          ∀ v < n, B.a aPr v =
            if (v ∈ newSrc n m T H Cp thr p ∧ p' r ≠ v) ∨ (v ∈ gl ∧ v ≠ r) then 1 else 0)

def finalProg (csr : Fin NA → Fin NA → Fin NA → Fin NA → Fin NV → Fin NV → HS)
    (sort : Fin NA → Fin NA → Fin NA → Fin NA → Fin NV → HS)
    (greedy : Fin NA → Fin NA → Fin NA → Fin NA → Fin NA → Fin NA → Fin NA → Fin NV → Fin NV → Fin NV → HS) :
    HS :=
  seqs [fn_G1, fn_G2 csr sort greedy, fn_G3]

theorem final_ok' (csr : Fin NA → Fin NA → Fin NA → Fin NA → Fin NV → Fin NV → HS)
    (sort : Fin NA → Fin NA → Fin NA → Fin NA → Fin NV → HS)
    (greedy : Fin NA → Fin NA → Fin NA → Fin NA → Fin NA → Fin NA → Fin NA → Fin NV → Fin NV → Fin NV → HS)
    (hc : CSRSpec csr) (hs : SortSpec sort) (hg : GreedySpec greedy) :
    FinalSpec' (finalProg csr sort greedy) := by
  intro K n m d LN LD r T H Cp A p p' NR hAr hRR hRm hdn hd hn2 hr hrn hp hp' hM hPO hPa hNR hNRm hRec hnn hFl
  have hK : Room K (8 * (n + m) + 16) := hRR.1
  have hR2 := hRR.2
  have hsz : 1 ≤ Nat.size (n + m) := by
    rw [Nat.one_le_iff_ne_zero, Ne, Nat.size_eq_zero]; omega
  unfold finalProg
  refine (IRuns.seqs_cons (c1 := n * 1500 + m * 600 + 430)
    (c2 := 1000 * (m + 1) * (Nat.size (n + m) + 1) + 7000 * (n + m + 1) + (n * 400 + m * 800 + 40 + 0))
    (fn_G1_runs n m d LN LD r (8 * (n + m) + 16) T H Cp A p p' NR hAr hK (by omega) (by omega)
      (by omega) hr hrn hp hp' hM hPO hPa hNR hNRm hRec hnn hFl) ?_).mono ?_ (fun _ h => h)
  swap
  · have h1 : 1000 * (m + 1) * (Nat.size (n + m) + 1) ≤ 1000 * (n + m + 1) * (Nat.size (n + m) + 1) :=
      Nat.mul_le_mul (by omega) le_rfl
    have h2 : 9000 * (n + m + 1) ≤ 9000 * (n + m + 1) * (Nat.size (n + m) + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    nlinarith
  intro B1 hB1
  have G1 := hB1.1
  refine IRuns.seqs_cons (fn_G2_runs csr sort greedy hc hs hg n m d LN LD r (8 * (n + m) + 16) T H Cp A B1 p p'
    NR hAr hK (by omega) hd hdn hRm hNRm hRec hnn hB1) ?_
  intro B2 ⟨F2, tl, gl, hT, hG, hc2, hA2, hgl⟩
  refine IRuns.seqs_cons (c2 := 0) (fn_G3_runs n m d LN LD r (8 * (n + m) + 16) T H Cp A B2 p p' NR gl hAr hK
    (by omega) (by omega) (by omega) hr hrn hp hp' hM hPO hPa hNR hNRm hRec hnn hFl
    (fn_Fr_trans (fn_Fr_mono G1 (fun _ h => h) (by decide)) (fn_Fr_mono F2 (fun _ h => h) (by decide)))
    (fun x hx => by rw [F2.2.1 aX2 (by decide)]; exact hB1.2.1 x hx) hc2 hA2
    (fun v hv => List.mem_range.1 (by simpa using fn_greedy_mem hG v hv)) hgl) ?_
  intro B3 ⟨F3, H1, H2, H3⟩
  refine (IRuns.seqs_nil _).mono le_rfl (fun _ e => e ▸ ⟨?_, H1, tl, gl, hT, hG, H2, H3⟩)
  exact fn_Fr_trans (fn_Fr_mono G1 (fun _ h => h) (by decide)) (fn_Fr_trans
    (fn_Fr_mono F2 (fun _ h => h) (by decide)) (fn_Fr_mono F3 (fun _ h => h) (by decide)))

end ChenCapacityTerminals.Exact.HV

end


