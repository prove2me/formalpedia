-- Prove2me | solution 1 for IdentifyControl.theorem_4_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:32:19.931062+00:00
-- url     : https://prove2.me/submissions/afc8de55-6889-4f28-bf1d-ab01aa9b0643

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph


set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl

namespace IC46

variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- A walk from `u` to `w` given by its list of arcs. -/
def IsWalk (G : Digraph V E) : V → V → List E → Prop
  | u, w, [] => u = w
  | u, w, a :: l => G.tail a = u ∧ IsWalk G (G.head a) w l

variable (G : Digraph V E)

@[simp] lemma isWalk_nil {u w : V} : IsWalk G u w [] ↔ u = w := Iff.rfl

@[simp] lemma isWalk_cons {u w : V} {a : E} {l : List E} :
    IsWalk G u w (a :: l) ↔ G.tail a = u ∧ IsWalk G (G.head a) w l := Iff.rfl

lemma isWalk_append {u w : V} {l₁ l₂ : List E} :
    IsWalk G u w (l₁ ++ l₂) ↔ ∃ x, IsWalk G u x l₁ ∧ IsWalk G x w l₂ := by
  induction l₁ generalizing u with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, isWalk_cons, ih]
    constructor
    · rintro ⟨h1, x, h2, h3⟩; exact ⟨x, ⟨h1, h2⟩, h3⟩
    · rintro ⟨x, ⟨h1, h2⟩, h3⟩; exact ⟨h1, x, h2, h3⟩

lemma IsWalk.append {u x w : V} {l₁ l₂ : List E} (h₁ : IsWalk G u x l₁) (h₂ : IsWalk G x w l₂) :
    IsWalk G u w (l₁ ++ l₂) := (isWalk_append G).2 ⟨x, h₁, h₂⟩

lemma isWalk_single {a : E} : IsWalk G (G.tail a) (G.head a) [a] := by simp

/-- reachability -/
def Reach (u w : V) : Prop := ∃ l, IsWalk G u w l

lemma Reach.refl (u : V) : Reach G u u := ⟨[], rfl⟩

lemma Reach.trans {u v w : V} (h₁ : Reach G u v) (h₂ : Reach G v w) : Reach G u w := by
  obtain ⟨l₁, h₁⟩ := h₁; obtain ⟨l₂, h₂⟩ := h₂; exact ⟨_, h₁.append G h₂⟩

lemma Reach.arc (a : E) : Reach G (G.tail a) (G.head a) := ⟨[a], isWalk_single G⟩

lemma IsWalk.reach_of_mem {u w : V} {l : List E} (h : IsWalk G u w l) {a : E} (ha : a ∈ l) :
    Reach G u (G.tail a) ∧ Reach G (G.head a) w := by
  induction l generalizing u with
  | nil => simp at ha
  | cons b l ih =>
    rw [isWalk_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨h.1 ▸ Reach.refl G _, ⟨l, h.2⟩⟩
    · obtain ⟨h1, h2⟩ := ih h.2 ha
      exact ⟨(h.1 ▸ Reach.arc G b).trans G h1, h2⟩

lemma IsWalk.start_eq {u w : V} {l : List E} (h : IsWalk G u w l) (hl : l ≠ []) :
    ∃ a l', l = a :: l' ∧ G.tail a = u := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a l' => exact ⟨a, l', rfl, h.1⟩

lemma IsWalk.take_get {u w : V} {l : List E} (h : IsWalk G u w l) (j : ℕ) (hj : j < l.length) :
    IsWalk G u (G.tail l[j]) (l.take j) := by
  induction l generalizing u j with
  | nil => simp at hj
  | cons a l ih =>
    rw [isWalk_cons] at h
    cases j with
    | zero => simp [h.1]
    | succ j =>
      simp only [List.take_succ_cons, isWalk_cons, List.getElem_cons_succ]
      exact ⟨h.1, ih h.2 j (by simpa using hj)⟩

lemma IsWalk.drop_get {u w : V} {l : List E} (h : IsWalk G u w l) (i : ℕ) (hi : i < l.length) :
    IsWalk G (G.tail l[i]) w (l.drop i) := by
  induction l generalizing u i with
  | nil => simp at hi
  | cons a l ih =>
    rw [isWalk_cons] at h
    cases i with
    | zero => simp [h.1, h.2]
    | succ i =>
      simp only [List.drop_succ_cons, List.getElem_cons_succ]
      exact ih h.2 i (by simpa using hi)

lemma IsWalk.chain {u w : V} {l : List E} (h : IsWalk G u w l) (i : ℕ) (hi : i + 1 < l.length) :
    G.head l[i] = G.tail l[i + 1] := by
  induction l generalizing u i with
  | nil => simp at hi
  | cons a l ih =>
    rw [isWalk_cons] at h
    cases i with
    | zero =>
      cases l with
      | nil => simp at hi
      | cons b l' => simp [h.2.1]
    | succ i =>
      simp only [List.getElem_cons_succ]
      exact ih h.2 i (by simpa using hi)

lemma IsWalk.last {u w : V} {l : List E} (h : IsWalk G u w l) (hl : l ≠ []) :
    G.head (l.getLast hl) = w := by
  induction l generalizing u with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    rw [isWalk_cons] at h
    cases l with
    | nil => simpa using h.2
    | cons b l' => rw [List.getLast_cons (by simp)]; exact ih h.2 (by simp)

lemma IsWalk.tail_first {u w : V} {l : List E} (h : IsWalk G u w l) (hl : 0 < l.length) :
    G.tail l[0] = u := by
  cases l with
  | nil => simp at hl
  | cons a l => exact h.1

/-- A closed nonempty walk whose tails are pairwise distinct is a directed cycle. -/
lemma cycle_of_closed_nodup {u : V} {l : List E} (h : IsWalk G u u l) (hl : l ≠ [])
    (hnd : (l.map G.tail).Nodup) : G.IsDirectedCycle l.toFinset := by
  obtain ⟨m, hm⟩ : ∃ m, l.length = m + 1 := by
    cases l with
    | nil => exact absurd rfl hl
    | cons a l => exact ⟨l.length, by simp⟩
  refine ⟨m, fun i => G.tail (l[i.val]'(by omega)), fun i => l[i.val]'(by omega), ?_, ?_, ?_⟩
  · intro i j hij
    simp only at hij
    have := (List.Nodup.getElem_inj_iff hnd (i := i.val) (j := j.val)
      (hi := by simp; omega) (hj := by simp; omega)).1 (by simpa using hij)
    exact Fin.ext this
  · intro i
    refine ⟨rfl, ?_⟩
    by_cases hi : i.val + 1 < m + 1
    · have hv : ((i + 1 : Fin (m+1)) : ℕ) = i.val + 1 := by
        rw [Fin.val_add_one_of_lt']; omega
      simp only [hv]
      exact h.chain G i.val (by omega)
    · have hi' : i.val = m := by omega
      have hv : ((i + 1 : Fin (m+1)) : ℕ) = 0 := by
        rw [Fin.val_add_one]; split_ifs with hh
        · rfl
        · exfalso; apply hh; ext; simp [hi']
      simp only [hv]
      rw [h.tail_first G (by omega)]
      have := h.last G hl
      rw [List.getLast_eq_getElem] at this
      simpa [hm, hi'] using this
  · ext a
    simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact ⟨⟨i, by omega⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact List.getElem_mem _

/-- In a DAG there is no closed nonempty walk. -/
lemma closed_walk_nil (hG : G.IsDAG) : ∀ (n : ℕ) {u : V} {l : List E}, l.length = n →
    IsWalk G u u l → l = [] := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u l hn h
  by_contra hl
  by_cases hnd : (l.map G.tail).Nodup
  · exact hG _ (cycle_of_closed_nodup G h hl hnd)
  · rw [List.nodup_iff_injective_get] at hnd
    simp only [Function.Injective, not_forall] at hnd
    obtain ⟨i, j, hij, hne⟩ := hnd
    simp only [List.get_eq_getElem, List.getElem_map] at hij
    -- wlog i < j
    have key : ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), i < j →
        G.tail l[i] = G.tail l[j] → False := by
      intro i j hi hj hij' heq
      have hw := (h.take_get G j hj)
      have hw2 := hw.drop_get G i (by simp; omega)
      simp only [List.getElem_take] at hw2
      rw [heq] at hw2
      have hlen : ((l.take j).drop i).length = j - i := by simp; omega
      have := ih (j - i) (by omega) (hlen.trans rfl) hw2
      have : ((l.take j).drop i).length = 0 := by rw [this]; rfl
      omega
    have hi := i.2; have hj := j.2
    simp only [List.length_map] at hi hj
    rcases lt_trichotomy i.val j.val with h1 | h1 | h1
    · exact key i j hi hj h1 hij
    · exact hne (Fin.ext h1)
    · exact key j i hj hi h1 hij.symm

lemma not_reach_of_arc (hG : G.IsDAG) (a : E) : ¬ Reach G (G.head a) (G.tail a) := by
  rintro ⟨l, hl⟩
  have := closed_walk_nil G hG _ rfl (show IsWalk G (G.tail a) (G.tail a) (a :: l) from ⟨rfl, hl⟩)
  simp at this

/-- A potential strictly increasing along arcs. -/
noncomputable def psi (v : V) : ℕ := by
  classical exact (Finset.univ.filter (fun u => Reach G u v)).card

lemma psi_mono {v w : V} (h : Reach G v w) : psi G v ≤ psi G w := by
  classical
  unfold psi
  apply Finset.card_le_card
  intro u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro hu; exact hu.trans G h

lemma psi_lt_arc (hG : G.IsDAG) (a : E) : psi G (G.tail a) < psi G (G.head a) := by
  classical
  unfold psi
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨G.head a, by simp [Reach.refl], ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact not_reach_of_arc G hG a
  · intro u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro hu; exact hu.trans G (Reach.arc G a)

lemma psi_lt_of_walk (hG : G.IsDAG) {u w : V} {l : List E} (h : IsWalk G u w l) (hl : l ≠ []) :
    psi G u < psi G w := by
  obtain ⟨a, l', rfl, ha⟩ := h.start_eq G hl
  rw [← ha]
  exact lt_of_lt_of_le (psi_lt_arc G hG a) (psi_mono G ⟨l', h.2⟩)

lemma psi_le_of_reach {u w : V} (h : Reach G u w) : psi G u ≤ psi G w := psi_mono G h

lemma reach_antisymm (hG : G.IsDAG) {u w : V} (h1 : Reach G u w) (h2 : Reach G w u) : u = w := by
  obtain ⟨l, hl⟩ := h1
  by_cases hnil : l = []
  · subst hnil; exact hl
  · have := psi_lt_of_walk G hG hl hnil
    have := psi_le_of_reach G h2
    omega

/-- vertex list of a walk from `u` -/
def verts (u : V) (l : List E) : List V := u :: l.map G.head

lemma IsWalk.pairwise_psi (hG : G.IsDAG) {u w : V} {l : List E} (h : IsWalk G u w l) :
    (verts G u l).Pairwise (fun x y => psi G x < psi G y) := by
  induction l generalizing u with
  | nil => simp [verts]
  | cons a l ih =>
    rw [isWalk_cons] at h
    have ih' := ih h.2
    simp only [verts, List.map_cons] at ih' ⊢
    rw [List.pairwise_cons]
    refine ⟨?_, ih'⟩
    intro y hy
    rw [← h.1]
    have hreach : Reach G (G.head a) y := by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact Reach.refl G _
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
        exact (h.2.reach_of_mem G hb).1.trans G (Reach.arc G b)
    exact lt_of_lt_of_le (psi_lt_arc G hG a) (psi_mono G hreach)

lemma IsWalk.verts_nodup (hG : G.IsDAG) {u w : V} {l : List E} (h : IsWalk G u w l) :
    (verts G u l).Nodup := by
  have := h.pairwise_psi G hG
  exact this.imp (fun hxy => by intro heq; rw [heq] at hxy; exact lt_irrefl _ hxy)

lemma IsWalk.nodup (hG : G.IsDAG) {u w : V} {l : List E} (h : IsWalk G u w l) : l.Nodup := by
  have := h.verts_nodup G hG
  simp only [verts, List.nodup_cons] at this
  exact List.Nodup.of_map _ this.2

lemma IsWalk.getElem_verts {u w : V} {l : List E} (h : IsWalk G u w l) (i : ℕ) (hi : i < l.length) :
    G.tail l[i] = (verts G u l)[i]'(by simp [verts]; omega) := by
  cases i with
  | zero => simp [verts, h.tail_first G hi]
  | succ i =>
    simp only [verts, List.getElem_cons_succ, List.getElem_map]
    exact (h.chain G i hi).symm

lemma IsWalk.isPath (hG : G.IsDAG) {u w : V} {l : List E} (h : IsWalk G u w l) :
    G.IsPath u w l.toFinset := by
  have hnd := h.verts_nodup G hG
  have hlen : (verts G u l).length = l.length + 1 := by simp [verts]
  refine ⟨l.length, fun i => (verts G u l)[i.val]'(by omega), fun i => l[i.val], ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hij)
  · simp [verts]
  · simp only [Fin.val_last]
    by_cases hl : l = []
    · subst hl; simpa [verts] using h
    · have := h.last G hl
      rw [List.getLast_eq_getElem] at this
      simp only [verts]
      rw [List.getElem_cons]
      split_ifs with h0
      · exfalso; apply hl; exact List.length_eq_zero_iff.1 h0
      · simp only [List.getElem_map]
        convert this using 3
  · intro i
    refine ⟨h.getElem_verts G i.val i.2, ?_⟩
    simp [verts]
  · ext a
    simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact List.getElem_mem _

lemma isWalk_ofFn : ∀ (m : ℕ) (v : Fin (m + 1) → V) (a : Fin m → E),
    (∀ i : Fin m, G.tail (a i) = v i.castSucc ∧ G.head (a i) = v i.succ) →
    IsWalk G (v 0) (v (Fin.last m)) (List.ofFn a) := by
  intro m
  induction m with
  | zero => intro v a _; simp
  | succ m ih =>
    intro v a ha
    rw [List.ofFn_succ, isWalk_cons]
    refine ⟨(ha 0).1, ?_⟩
    have := ih (fun i => v i.succ) (fun i => a i.succ) (fun i => by
      refine ⟨?_, (ha i.succ).2⟩
      rw [(ha i.succ).1]; rfl)
    rw [(ha 0).2]
    simpa using this

lemma IsPath.walk {u w : V} {P : Finset E} (h : G.IsPath u w P) :
    ∃ l, IsWalk G u w l ∧ l.toFinset = P := by
  obtain ⟨m, v, a, _, hv0, hvl, ha, rfl⟩ := h
  refine ⟨List.ofFn a, ?_, ?_⟩
  · rw [← hv0, ← hvl]; exact isWalk_ofFn G m v a ha
  · ext e; simp [List.mem_ofFn]

end IC46


set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl

namespace IC46

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Digraph V E)

/-- an arc on some `s`-`t` walk -/
def Good (s t : V) (e : E) : Prop := Reach G s (G.tail e) ∧ Reach G (G.head e) t

lemma path_good {s t : V} {P : Finset E} (h : G.IsPath s t P) {e : E} (he : e ∈ P) :
    Good G s t e := by
  obtain ⟨l, hl, rfl⟩ := IsPath.walk G h
  exact hl.reach_of_mem G (List.mem_toFinset.1 he)

/-- net inflow -/
noncomputable def bal (x : E → ℝ) (v : V) : ℝ :=
  ∑ e, (if G.head e = v then x e else 0) - ∑ e, (if G.tail e = v then x e else 0)

lemma mem_Xflow_iff {s t : V} {x : E → ℝ} :
    x ∈ G.Xflow s t ↔ (∀ e, 0 ≤ x e) ∧
      ∀ v, bal G x v = (if v = t then 1 else 0) - (if v = s then 1 else 0) := by
  classical
  unfold Digraph.Xflow bal
  simp only [Set.mem_setOf_eq, Finset.sum_filter]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun v => ?_⟩
    have := h2 v
    convert this using 3 <;> (try congr 1)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun v => ?_⟩
    have := h2 v
    convert this using 3 <;> (try congr 1)

lemma exists_pos_of_sum_pos' {f : E → ℝ} (h : 0 < ∑ e, f e) : ∃ e, 0 < f e := by
  by_contra hc
  push Not at hc
  have : ∑ e, f e ≤ 0 := Finset.sum_nonpos (fun e _ => hc e)
  linarith

lemma psi_le_card (v : V) : psi G v ≤ Fintype.card V := by
  classical
  unfold psi
  exact (Finset.card_filter_le _ _).trans (le_of_eq Finset.card_univ)

lemma reach_last_arc {u w : V} (h : Reach G u w) (hne : u ≠ w) :
    ∃ a, G.head a = w ∧ Reach G u (G.tail a) := by
  obtain ⟨l, hl⟩ := h
  have hl0 : l ≠ [] := by rintro rfl; exact hne hl
  refine ⟨l.getLast hl0, hl.last G hl0, (hl.reach_of_mem G (List.getLast_mem hl0)).1⟩

section flows
variable (hG : G.IsDAG) {s t : V}
include hG

lemma flow_back {x : E → ℝ} (hx : x ∈ G.Xflow s t) :
    ∀ n, ∀ u, psi G u = n → (∃ e, G.tail e = u ∧ 0 < x e) → Reach G s u := by
  rw [mem_Xflow_iff] at hx
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u hu ⟨e0, he0, hpos⟩
  by_cases hus : u = s
  · subst hus; exact Reach.refl G _
  have hb := hx.2 u
  simp only [hus, if_false, sub_zero] at hb
  have hout : x e0 ≤ ∑ e, (if G.tail e = u then x e else 0) := by
    have := Finset.single_le_sum (f := fun e => if G.tail e = u then x e else 0)
      (fun e _ => by split_ifs <;> simp [hx.1 e]) (Finset.mem_univ e0)
    simpa [he0] using this
  have hin : 0 < ∑ e, (if G.head e = u then x e else 0) := by
    unfold bal at hb
    have : (0:ℝ) ≤ if u = t then 1 else 0 := by split_ifs <;> norm_num
    linarith
  obtain ⟨e1, he1⟩ := exists_pos_of_sum_pos' hin
  have hh : G.head e1 = u := by by_contra hc; simp [hc] at he1
  have hx1 : 0 < x e1 := by simpa [hh] using he1
  have hlt : psi G (G.tail e1) < n := by rw [← hu, ← hh]; exact psi_lt_arc G hG e1
  have := ih _ hlt (G.tail e1) rfl ⟨e1, rfl, hx1⟩
  rw [← hh]; exact this.trans G (Reach.arc G e1)

lemma flow_fwd {x : E → ℝ} (hx : x ∈ G.Xflow s t) :
    ∀ n, ∀ w, Fintype.card V - psi G w = n → (∃ e, G.head e = w ∧ 0 < x e) → Reach G w t := by
  rw [mem_Xflow_iff] at hx
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hw ⟨e0, he0, hpos⟩
  by_cases hwt : w = t
  · subst hwt; exact Reach.refl G _
  have hb := hx.2 w
  simp only [hwt, if_false, zero_sub] at hb
  have hin : x e0 ≤ ∑ e, (if G.head e = w then x e else 0) := by
    have := Finset.single_le_sum (f := fun e => if G.head e = w then x e else 0)
      (fun e _ => by split_ifs <;> simp [hx.1 e]) (Finset.mem_univ e0)
    simpa [he0] using this
  have hout : 0 < ∑ e, (if G.tail e = w then x e else 0) := by
    unfold bal at hb
    have : (0:ℝ) ≤ if w = s then 1 else 0 := by split_ifs <;> norm_num
    linarith
  obtain ⟨e1, he1⟩ := exists_pos_of_sum_pos' hout
  have hh : G.tail e1 = w := by by_contra hc; simp [hc] at he1
  have hx1 : 0 < x e1 := by simpa [hh] using he1
  have hlt0 : psi G w < psi G (G.head e1) := by rw [← hh]; exact psi_lt_arc G hG e1
  have hle := psi_le_card G (G.head e1)
  have hlt : Fintype.card V - psi G (G.head e1) < n := by omega
  have := ih _ hlt (G.head e1) rfl ⟨e1, rfl, hx1⟩
  rw [← hh]; exact (Reach.arc G e1).trans G this

lemma flow_good {x : E → ℝ} (hx : x ∈ G.Xflow s t) {e : E} (he : 0 < x e) : Good G s t e :=
  ⟨flow_back G hG hx _ _ rfl ⟨e, rfl, he⟩, flow_fwd G hG hx _ _ rfl ⟨e, rfl, he⟩⟩

lemma flow_zero_of_not_good {x : E → ℝ} (hx : x ∈ G.Xflow s t) {e : E} (he : ¬ Good G s t e) :
    x e = 0 := by
  have h0 := ((mem_Xflow_iff G).1 hx).1 e
  by_contra hne
  exact he (flow_good G hG hx (lt_of_le_of_ne h0 (Ne.symm hne)))

end flows

/-- A set of "parent" arcs: good arcs, at most one into each vertex, covering every head of a
good arc. -/
structure IsParentSet (s t : V) (T : Finset E) : Prop where
  good : ∀ e ∈ T, Good G s t e
  uniq : ∀ e ∈ T, ∀ e' ∈ T, G.head e = G.head e' → e = e'
  cover : ∀ e, Good G s t e → ∃ e' ∈ T, G.head e' = G.head e

lemma exists_parentSet (s t : V) : ∃ T, IsParentSet G s t T := by
  classical
  let idx := Fintype.equivFin E
  refine ⟨Finset.univ.filter (fun e => Good G s t e ∧
    ∀ e', Good G s t e' → G.head e' = G.head e → idx e ≤ idx e'), ?_, ?_, ?_⟩
  · intro e he; exact (Finset.mem_filter.1 he).2.1
  · intro e he e' he' hh
    have h1 := (Finset.mem_filter.1 he).2
    have h2 := (Finset.mem_filter.1 he').2
    have a := h1.2 e' h2.1 hh.symm
    have b := h2.2 e h1.1 hh
    exact idx.injective (le_antisymm a b)
  · intro e he
    obtain ⟨e', he', hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter (fun e' => Good G s t e' ∧ G.head e' = G.head e)) idx
      ⟨e, by simp [he]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he'
    refine ⟨e', ?_, he'.2⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨he'.1, fun e'' hg hh => hmin e'' ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hg, hh.trans he'.2⟩

/-- good arcs outside `T` -/
noncomputable def Fset (s t : V) (T : Finset E) : Finset E := by
  classical exact Finset.univ.filter (fun e => Good G s t e ∧ e ∉ T)

lemma mem_Fset {s t : V} {T : Finset E} {e : E} : e ∈ Fset G s t T ↔ Good G s t e ∧ e ∉ T := by
  classical
  unfold Fset; simp

/-- The good arcs outside a parent set identify unit flows. -/
lemma flow_identifying (hG : G.IsDAG) {s t : V} {T : Finset E} (hT : IsParentSet G s t T) :
    IsIdentifying (G.Xflow s t) (Fset G s t T) := by
  classical
  intro x hx x' hx' hne
  by_contra hcon
  push Not at hcon
  apply hne
  have hagree : ∀ e, e ∉ T → x e = x' e := by
    intro e heT
    by_cases hg : Good G s t e
    · exact hcon e ((mem_Fset G).2 ⟨hg, heT⟩)
    · rw [flow_zero_of_not_good G hG hx hg, flow_zero_of_not_good G hG hx' hg]
  have hbal : ∀ v, bal G x v = bal G x' v := by
    intro v; rw [((mem_Xflow_iff G).1 hx).2 v, ((mem_Xflow_iff G).1 hx').2 v]
  have key : ∀ n, ∀ e ∈ T, Fintype.card V - psi G (G.head e) = n → x e = x' e := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro e he hn
    have hb := hbal (G.head e)
    unfold bal at hb
    have hin : ∀ y : E → ℝ, (∀ g, g ∉ T → x g = x' g) →
        ∑ g, (if G.head g = G.head e then x g else 0) -
          ∑ g, (if G.head g = G.head e then x' g else 0) = x e - x' e := by
      intro y _
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single e]
      · simp
      · intro g _ hge
        by_cases hh : G.head g = G.head e
        · have hgT : g ∉ T := fun hgT => hge (hT.uniq g hgT e he hh)
          simp [hh, hagree g hgT]
        · simp [hh]
      · simp
    have hout : ∑ g, (if G.tail g = G.head e then x g else 0) =
        ∑ g, (if G.tail g = G.head e then x' g else 0) := by
      apply Finset.sum_congr rfl
      intro g _
      by_cases hh : G.tail g = G.head e
      · simp only [hh, if_true]
        by_cases hgT : g ∈ T
        · have hlt0 : psi G (G.head e) < psi G (G.head g) := by
            rw [← hh]; exact psi_lt_arc G hG g
          have hle := psi_le_card G (G.head g)
          exact ih _ (by omega) g hgT rfl
        · exact hagree g hgT
      · simp [hh]
    have := hin x hagree
    linarith
  funext e
  by_cases heT : e ∈ T
  · exact key _ e heT rfl
  · exact hagree e heT

end IC46


set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl

namespace IC46

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Digraph V E)

/-- the tree path to `v` along parent arcs in `T` -/
lemma psi_choose_lt (hG : G.IsDAG) (T : Finset E) (v : V) (h : ∃ e ∈ T, G.head e = v) :
    psi G (G.tail (Classical.choose h)) < psi G v := by
  have h1 := psi_lt_arc G hG (Classical.choose h)
  rw [(Classical.choose_spec h).2] at h1
  exact h1

noncomputable def tpath {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Digraph V E) (hG : G.IsDAG) (T : Finset E) (v : V) : List E :=
  if h : ∃ e ∈ T, G.head e = v then
    have : psi G (G.tail (Classical.choose h)) < psi G v := psi_choose_lt G hG T v h
    tpath G hG T (G.tail (Classical.choose h)) ++ [Classical.choose h]
  else []
termination_by psi G v

lemma tpath_eq (hG : G.IsDAG) (T : Finset E) (v : V) :
    tpath G hG T v = if h : ∃ e ∈ T, G.head e = v then
      tpath G hG T (G.tail (Classical.choose h)) ++ [Classical.choose h] else [] := by
  conv_lhs => unfold tpath

section tree
variable (hG : G.IsDAG) (T : Finset E)

lemma tpath_mem_T : ∀ v, ∀ f ∈ tpath G hG T v, f ∈ T := by
  intro v
  induction h : psi G v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
  intro f hf
  rw [tpath_eq] at hf
  split_ifs at hf with hh
  · rcases List.mem_append.1 hf with hf | hf
    · have hlt : psi G (G.tail (Classical.choose hh)) < n := by
        have h1 := psi_lt_arc G hG (Classical.choose hh)
        rw [(Classical.choose_spec hh).2] at h1; omega
      exact ih _ hlt _ rfl f hf
    · rw [List.mem_singleton] at hf; rw [hf]; exact (Classical.choose_spec hh).1
  · simp at hf

lemma tpath_suffix : ∀ v, ∀ f ∈ tpath G hG T v, ∃ suf,
    tpath G hG T v = tpath G hG T (G.head f) ++ suf ∧ IsWalk G (G.head f) v suf := by
  intro v
  induction h : psi G v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
  intro f hf
  rw [tpath_eq] at hf
  split_ifs at hf with hh
  · have hc := Classical.choose_spec hh
    rcases List.mem_append.1 hf with hf | hf
    · have hlt : psi G (G.tail (Classical.choose hh)) < n := by
        have h1 := psi_lt_arc G hG (Classical.choose hh)
        rw [hc.2] at h1; omega
      obtain ⟨suf, hs1, hs2⟩ := ih _ hlt _ rfl f hf
      refine ⟨suf ++ [Classical.choose hh], ?_, ?_⟩
      · rw [tpath_eq, dif_pos hh, hs1, List.append_assoc]
      · refine hs2.append G ?_
        have h1 := isWalk_single G (a := Classical.choose hh)
        rw [hc.2] at h1; exact h1
    · rw [List.mem_singleton] at hf
      rw [hf]
      refine ⟨[], by rw [hc.2, List.append_nil], ?_⟩
      exact hc.2
  · simp at hf

variable {s t : V} {T}

lemma tpath_walk (hT : IsParentSet G s t T) :
    ∀ v, Reach G s v → Reach G v t → IsWalk G s v (tpath G hG T v) := by
  intro v
  induction h : psi G v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
  intro hsv hvt
  by_cases hvs : v = s
  · subst hvs
    rw [tpath_eq, dif_neg]
    · rfl
    · rintro ⟨e, heT, hes⟩
      have hg := hT.good e heT
      apply not_reach_of_arc G hG e
      rw [hes]; exact hg.1
  · obtain ⟨a, ha, hsa⟩ := reach_last_arc G hsv (Ne.symm hvs)
    have hga : Good G s t a := ⟨hsa, by rw [ha]; exact hvt⟩
    obtain ⟨e', he'T, he'h⟩ := hT.cover a hga
    have hh : ∃ e ∈ T, G.head e = v := ⟨e', he'T, he'h.trans ha⟩
    rw [tpath_eq, dif_pos hh]
    have hc := Classical.choose_spec hh
    have hgc := hT.good _ hc.1
    have hlt : psi G (G.tail (Classical.choose hh)) < n := by
      have h1 := psi_lt_arc G hG (Classical.choose hh)
      rw [hc.2] at h1; omega
    have := ih _ hlt _ rfl hgc.1 ((Reach.arc G _).trans G (by rw [hc.2]; exact hvt))
    refine this.append G ?_
    have h1 := isWalk_single G (a := Classical.choose hh)
    rw [hc.2] at h1; exact h1

end tree

lemma not_mem_of_nodup_append {A B : List E} (h : (A ++ B).Nodup) {x : E} (hx : x ∈ A) :
    x ∉ B := fun hb => (List.disjoint_of_nodup_append h) hx hb

section count
variable (hG : G.IsDAG) {s t : V} {T : Finset E} (hT : IsParentSet G s t T)
variable {S : Finset E} (hS : IsIdentifying (G.Xpath s t) S) (hSg : ∀ f ∈ S, Good G s t f)

lemma indicator_inj {P P' : Finset E} (h : Digraph.indicator P = Digraph.indicator P') :
    P = P' := by
  classical
  ext e
  have := congrFun h e
  unfold Digraph.indicator at this
  by_cases h1 : e ∈ P <;> by_cases h2 : e ∈ P' <;> simp_all

include hG hS in
lemma toFinset_eq_of_trace {l l' : List E} (hl : IsWalk G s t l) (hl' : IsWalk G s t l')
    (htr : ∀ f ∈ S, f ∈ l ↔ f ∈ l') : l.toFinset = l'.toFinset := by
  classical
  by_contra hne
  have h1 : Digraph.indicator l.toFinset ∈ G.Xpath s t := ⟨_, hl.isPath G hG, rfl⟩
  have h2 : Digraph.indicator l'.toFinset ∈ G.Xpath s t := ⟨_, hl'.isPath G hG, rfl⟩
  obtain ⟨f, hfS, hf⟩ := hS _ h1 _ h2 (fun h => hne (indicator_inj h))
  apply hf
  unfold Digraph.indicator
  have := htr f hfS
  simp only [List.mem_toFinset]
  by_cases h3 : f ∈ l
  · simp [h3, this.1 h3]
  · have h4 : f ∉ l' := fun h4 => h3 (this.2 h4)
    simp [h3, h4]

/-- trace of the tree path -/
noncomputable def tau (v : V) : Finset E := by
  classical exact (tpath G hG T v).toFinset.filter (· ∈ S)

omit hT in
lemma mem_tau {v : V} {f : E} : f ∈ tau G hG (T := T) (S := S) v ↔ f ∈ tpath G hG T v ∧ f ∈ S := by
  classical
  unfold tau; simp

/-- candidate end vertices -/
def VtProp (w b : V) : Prop :=
  (b = t ∨ ∃ f ∈ S, G.tail f = b) ∧ (∃ q, IsWalk G w b q ∧ ∀ g ∈ q, g ∉ S) ∧ Reach G b t

lemma exists_vt : ∀ (l : List E) (w : V), IsWalk G w t l → ∃ b, VtProp G (t := t) (S := S) w b := by
  intro l
  induction l with
  | nil => intro w hw; exact ⟨t, Or.inl rfl, ⟨[], hw, by simp⟩, Reach.refl G t⟩
  | cons a l ih =>
    intro w hw
    rw [isWalk_cons] at hw
    by_cases haS : a ∈ S
    · exact ⟨w, Or.inr ⟨a, haS, hw.1⟩, ⟨[], rfl, by simp⟩, ⟨a :: l, hw.1, hw.2⟩⟩
    · obtain ⟨b, hb1, ⟨q, hq, hqS⟩, hb3⟩ := ih _ hw.2
      refine ⟨b, hb1, ⟨a :: q, ⟨hw.1, hq⟩, ?_⟩, hb3⟩
      intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · exact haS
      · exact hqS g hg

noncomputable def vt (e : E) : V := by
  classical exact
  if h : ∃ b, VtProp G (t := t) (S := S) (G.head e) b then Classical.choose h else t

noncomputable def qp (e : E) : List E := by
  classical exact
  if h : ∃ q, IsWalk G (G.head e) (vt G (t := t) (S := S) e) q ∧ ∀ g ∈ q, g ∉ S
  then Classical.choose h else []

noncomputable def rp (b : V) : List E := by
  classical exact if h : ∃ r, IsWalk G b t r then Classical.choose h else []

lemma vt_spec {e : E} (he : Good G s t e) :
    VtProp G (t := t) (S := S) (G.head e) (vt G (t := t) (S := S) e) := by
  classical
  obtain ⟨l, hl⟩ := he.2
  have h := exists_vt G (t := t) (S := S) l _ hl
  unfold vt; rw [dif_pos h]; exact Classical.choose_spec h

lemma qp_spec {e : E} (he : Good G s t e) :
    IsWalk G (G.head e) (vt G (t := t) (S := S) e) (qp G (t := t) (S := S) e) ∧
      ∀ g ∈ qp G (t := t) (S := S) e, g ∉ S := by
  classical
  have h := (vt_spec G (S := S) he).2.1
  unfold qp; rw [dif_pos h]; exact Classical.choose_spec h

lemma rp_spec {b : V} (h : Reach G b t) : IsWalk G b t (rp G (t := t) b) := by
  classical
  have h' : ∃ r, IsWalk G b t r := h
  unfold rp; rw [dif_pos h']; exact Classical.choose_spec h'

/-- canonical walk through `e` -/
noncomputable def W (e : E) : List E :=
  tpath G hG T (G.tail e) ++ [e] ++ qp G (t := t) (S := S) e ++
    rp G (t := t) (vt G (t := t) (S := S) e)

include hT in
lemma W_walk {e : E} (he : Good G s t e) :
    IsWalk G s t (W G hG (t := t) (T := T) (S := S) e) := by
  have hv := vt_spec G (S := S) he
  have hq := qp_spec G (S := S) he
  have h1 := tpath_walk G hG hT (G.tail e) he.1 ((Reach.arc G e).trans G he.2)
  unfold W
  exact ((h1.append G (isWalk_single G)).append G hq.1).append G (rp_spec G hv.2.2)

lemma W_trace {e : E} (he : Good G s t e) (heS : e ∉ S) {f : E} (hf : f ∈ S) :
    f ∈ W G hG (t := t) (T := T) (S := S) e ↔
      f ∈ tpath G hG T (G.tail e) ∨ f ∈ rp G (t := t) (vt G (t := t) (S := S) e) := by
  have hq := (qp_spec G (S := S) he).2
  unfold W
  simp only [List.mem_append, List.mem_singleton]
  constructor
  · rintro (((h | h) | h) | h)
    · exact Or.inl h
    · exact absurd (h ▸ hf) heS
    · exact absurd hf (hq f h)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inr h

include hG hT in
lemma e_not_mem_rp {e : E} (he : Good G s t e) :
    e ∉ rp G (t := t) (vt G (t := t) (S := S) e) := by
  have hnd := (W_walk G hG hT (S := S) he).nodup G hG
  unfold W at hnd
  exact not_mem_of_nodup_append hnd (by simp)

include hG hT hS in
lemma inj_claim {e e' : E} (he : Good G s t e) (heT : e ∉ T) (heS : e ∉ S)
    (he' : Good G s t e') (he'T : e' ∉ T) (he'S : e' ∉ S)
    (hτ : tau G hG (T := T) (S := S) (G.tail e) = tau G hG (T := T) (S := S) (G.tail e'))
    (hb : vt G (t := t) (S := S) e = vt G (t := t) (S := S) e') : e = e' := by
  have hW := W_walk G hG hT (S := S) he
  have hW' := W_walk G hG hT (S := S) he'
  have heq := toFinset_eq_of_trace G hG hS hW hW' (by
    intro f hf
    rw [W_trace G hG he heS hf, W_trace G hG he' he'S hf, hb]
    have : f ∈ tpath G hG T (G.tail e) ↔ f ∈ tpath G hG T (G.tail e') := by
      have h1 := (mem_tau G hG (T := T) (S := S) (v := G.tail e) (f := f))
      have h2 := (mem_tau G hG (T := T) (S := S) (v := G.tail e') (f := f))
      rw [hτ] at h1
      constructor
      · intro h; exact (h2.1 (h1.2 ⟨h, hf⟩)).1
      · intro h; exact (h1.1 (h2.2 ⟨h, hf⟩)).1
    rw [this])
  -- analyse membership
  have memW : ∀ {a b : E}, Good G s t a → Good G s t b → b ∉ T →
      b ∈ W G hG (t := t) (T := T) (S := S) a →
      b ∉ rp G (t := t) (vt G (t := t) (S := S) a) →
      b = a ∨ b ∈ qp G (t := t) (S := S) a := by
    intro a b _ _ hbT hbW hbr
    unfold W at hbW
    simp only [List.mem_append, List.mem_singleton] at hbW
    rcases hbW with (((h | h) | h) | h)
    · exact absurd (tpath_mem_T G hG T _ _ h) hbT
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hbr
  have h1 : e ∈ W G hG (t := t) (T := T) (S := S) e' := by
    rw [← List.mem_toFinset, ← heq, List.mem_toFinset]; unfold W; simp
  have h2 : e' ∈ W G hG (t := t) (T := T) (S := S) e := by
    rw [← List.mem_toFinset, heq, List.mem_toFinset]; unfold W; simp
  have hr1 : e ∉ rp G (t := t) (vt G (t := t) (S := S) e') := by
    rw [← hb]; exact e_not_mem_rp G hG hT he
  have hr2 : e' ∉ rp G (t := t) (vt G (t := t) (S := S) e) := by
    rw [hb]; exact e_not_mem_rp G hG hT he'
  rcases memW he' he heT h1 hr1 with h | h
  · exact h
  rcases memW he he' he'T h2 hr2 with h' | h'
  · exact h'.symm
  exfalso
  have r1 := ((qp_spec G (S := S) he').1.reach_of_mem G h).1
  have r2 := ((qp_spec G (S := S) he).1.reach_of_mem G h').1
  exact not_reach_of_arc G hG e (r2.trans G ((Reach.arc G e').trans G r1))

include hG hT hS in
lemma allowed_claim {e : E} (he : Good G s t e) (heT : e ∉ T) (heS : e ∉ S) :
    tau G hG (T := T) (S := S) (G.tail e) ≠
      tau G hG (T := T) (S := S) (vt G (t := t) (S := S) e) := by
  intro hτ
  set b := vt G (t := t) (S := S) e with hbdef
  have hv := vt_spec G (S := S) he
  have hq := qp_spec G (S := S) he
  have hsb : Reach G s b :=
    he.1.trans G ((Reach.arc G e).trans G ⟨_, hq.1⟩)
  have hW := W_walk G hG hT (S := S) he
  have hW' : IsWalk G s t (tpath G hG T b ++ rp G (t := t) b) :=
    (tpath_walk G hG hT b hsb hv.2.2).append G (rp_spec G hv.2.2)
  have heq := toFinset_eq_of_trace G hG hS hW hW' (by
    intro f hf
    rw [W_trace G hG he heS hf, List.mem_append]
    have h1 := (mem_tau G hG (T := T) (S := S) (v := G.tail e) (f := f))
    have h2 := (mem_tau G hG (T := T) (S := S) (v := b) (f := f))
    rw [hτ] at h1
    constructor
    · rintro (h | h)
      · exact Or.inl (h2.1 (h1.2 ⟨h, hf⟩)).1
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h1.1 (h2.2 ⟨h, hf⟩)).1
      · exact Or.inr h)
  have h1 : e ∈ tpath G hG T b ++ rp G (t := t) b := by
    rw [← List.mem_toFinset, ← heq, List.mem_toFinset]; unfold W; simp
  rcases List.mem_append.1 h1 with h | h
  · exact heT (tpath_mem_T G hG T _ _ h)
  · exact e_not_mem_rp G hG hT he h

end count

end IC46


set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl

namespace IC46

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Digraph V E)

/-- pair counting: `2 * #{(g,f) : h f < h g} + |A| ≤ |A|^2` -/
lemma pair_count {α : Type} [DecidableEq α] (A : Finset α) (h : α → ℕ) :
    2 * ∑ g ∈ A, (A.filter (fun f => h f < h g)).card + A.card ≤ A.card * A.card := by
  have e1 : ∑ g ∈ A, (A.filter (fun f => h f < h g)).card =
      ∑ g ∈ A, ∑ f ∈ A, (if h f < h g then 1 else 0) := by
    apply Finset.sum_congr rfl; intro g _; rw [Finset.card_filter]
  have e2 : ∑ g ∈ A, (A.filter (fun f => h f < h g)).card =
      ∑ g ∈ A, ∑ f ∈ A, (if h g < h f then 1 else 0) := by
    rw [e1, Finset.sum_comm]
  have key : (∑ g ∈ A, ∑ f ∈ A, (if h f < h g then 1 else 0)) +
      (∑ g ∈ A, ∑ f ∈ A, (if h g < h f then 1 else 0)) +
      (∑ g ∈ A, ∑ f ∈ A, (if f = g then 1 else 0)) ≤ ∑ g ∈ A, ∑ f ∈ A, 1 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro g _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro f _
    by_cases h1 : h f < h g
    · have h2 : ¬ h g < h f := by omega
      have h3 : f ≠ g := by rintro rfl; omega
      simp [h1, h2, h3]
    · by_cases h2 : h g < h f
      · have h3 : f ≠ g := by rintro rfl; omega
        simp [h1, h2, h3]
      · simp only [h1, h2, if_false]; split_ifs <;> omega
  have e3 : ∑ g ∈ A, ∑ f ∈ A, (if f = g then 1 else 0) = A.card := by simp
  have e4 : ∑ g ∈ A, ∑ f ∈ A, (1:ℕ) = A.card * A.card := by simp
  rw [e3, e4, ← e1, ← e2] at key
  linarith

lemma sum_insert_le' {β : Type} [DecidableEq β] (a : β) (s : Finset β) (f : β → ℕ) :
    ∑ x ∈ insert a s, f x ≤ f a + ∑ x ∈ s, f x := by
  by_cases ha : a ∈ s
  · rw [Finset.insert_eq_of_mem ha]; omega
  · rw [Finset.sum_insert ha]

section count
variable (hG : G.IsDAG) {s t : V} {T : Finset E} (hT : IsParentSet G s t T)
variable {S : Finset E} (hS : IsIdentifying (G.Xpath s t) S) (hSg : ∀ f ∈ S, Good G s t f)

/-- the last arc of a trace -/
noncomputable def lastArc (τ : Finset E) : Option E :=
  if h : τ.Nonempty then some (Classical.choose (τ.exists_max_image (fun f => psi G (G.head f)) h))
  else none

lemma lastArc_spec_some {τ : Finset E} {f : E} (h : lastArc G τ = some f) :
    f ∈ τ ∧ ∀ g ∈ τ, psi G (G.head g) ≤ psi G (G.head f) := by
  unfold lastArc at h
  split_ifs at h with hne
  · simp only [Option.some.injEq] at h
    subst h
    exact Classical.choose_spec (τ.exists_max_image (fun f => psi G (G.head f)) hne)

lemma lastArc_none {τ : Finset E} (h : lastArc G τ = none) : τ = ∅ := by
  unfold lastArc at h
  split_ifs at h with hne
  exact Finset.not_nonempty_iff_eq_empty.1 hne

lemma tau_of_last {v : V} {f : E}
    (h : lastArc G (tau G hG (T := T) (S := S) v) = some f) :
    tau G hG (T := T) (S := S) v = tau G hG (T := T) (S := S) (G.head f) ∧ f ∈ S ∧ f ∈ T ∧
      f ∈ tpath G hG T v := by
  obtain ⟨hf, hmax⟩ := lastArc_spec_some G h
  rw [mem_tau] at hf
  obtain ⟨suf, hsuf, hwalk⟩ := tpath_suffix G hG T v f hf.1
  refine ⟨?_, hf.2, tpath_mem_T G hG T v f hf.1, hf.1⟩
  ext g
  rw [mem_tau, mem_tau, hsuf, List.mem_append]
  constructor
  · rintro ⟨hg | hg, hgS⟩
    · exact ⟨hg, hgS⟩
    · exfalso
      have hgτ : g ∈ tau G hG (T := T) (S := S) v := by
        rw [mem_tau, hsuf]; exact ⟨List.mem_append_right _ hg, hgS⟩
      have h1 := hmax g hgτ
      have h2 := psi_mono G (hwalk.reach_of_mem G hg).1
      have h3 := psi_lt_arc G hG g
      omega
  · rintro ⟨hg, hgS⟩; exact ⟨Or.inl hg, hgS⟩

lemma tau_mem_image (v : V) : tau G hG (T := T) (S := S) v ∈
    ((Finset.univ.image (tau G hG (T := T) (S := S))) : Set (Finset E)) := by
  rw [Finset.coe_image]; exact ⟨v, Finset.mem_coe.2 (Finset.mem_univ v), rfl⟩

lemma lastArc_injOn :
    Set.InjOn (lastArc G) ((Finset.univ.image (tau G hG (T := T) (S := S))) : Set (Finset E)) := by
  intro τ1 h1 τ2 h2 heq
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at h1 h2
  obtain ⟨v1, rfl⟩ := h1; obtain ⟨v2, rfl⟩ := h2
  cases hl : lastArc G (tau G hG (T := T) (S := S) v1) with
  | none =>
    rw [hl] at heq
    rw [lastArc_none G hl, lastArc_none G heq.symm]
  | some f =>
    rw [hl] at heq
    rw [(tau_of_last G hG hl).1, (tau_of_last G hG heq.symm).1]

/-- the set of traces -/
noncomputable def Theta : Finset (Finset E) := Finset.univ.image (tau G hG (T := T) (S := S))

/-- traces allowed at end vertex `b` -/
noncomputable def ThetaB (b : V) : Finset (Finset E) := by
  classical exact (Theta G hG (T := T) (S := S)).filter (fun τ' =>
    τ' ≠ tau G hG (T := T) (S := S) b ∧ ∃ v, tau G hG (T := T) (S := S) v = τ' ∧ psi G v < psi G b)

lemma mem_ThetaB {b : V} {τ' : Finset E} : τ' ∈ ThetaB G hG (T := T) (S := S) b ↔
    τ' ≠ tau G hG (T := T) (S := S) b ∧ ∃ v, tau G hG (T := T) (S := S) v = τ' ∧ psi G v < psi G b := by
  classical
  unfold ThetaB Theta
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨h1, v, h2, h3⟩; exact ⟨⟨v, h2⟩, h1, v, h2, h3⟩

/-- `S ∩ T` -/
noncomputable def ST : Finset E := by classical exact S.filter (· ∈ T)

lemma mem_ST {f : E} : f ∈ ST (T := T) (S := S) ↔ f ∈ S ∧ f ∈ T := by
  classical unfold ST; simp

lemma lastArc_mem {v : V} {f : E} (h : lastArc G (tau G hG (T := T) (S := S) v) = some f) :
    f ∈ ST (T := T) (S := S) ∧ psi G (G.head f) ≤ psi G v := by
  obtain ⟨_, hfS, hfT, hft⟩ := tau_of_last G hG h
  refine ⟨(mem_ST).2 ⟨hfS, hfT⟩, ?_⟩
  obtain ⟨suf, _, hw⟩ := tpath_suffix G hG T v f hft
  exact psi_mono G ⟨suf, hw⟩

lemma card_Theta_le : (Theta G hG (T := T) (S := S)).card ≤ (ST (T := T) (S := S)).card + 1 := by
  classical
  have hmaps : Set.MapsTo (lastArc G) (Theta G hG (T := T) (S := S) : Set (Finset E))
      (insert none ((ST (T := T) (S := S)).image some) : Finset (Option E)) := by
    intro τ hτ
    unfold Theta at hτ
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hτ
    obtain ⟨v, rfl⟩ := hτ
    cases hl : lastArc G (tau G hG (T := T) (S := S) v) with
    | none => simp
    | some f =>
      have := (lastArc_mem G hG hl).1
      simp [this]
  have := Finset.card_le_card_of_injOn (lastArc G) hmaps (lastArc_injOn G hG)
  refine this.trans ?_
  exact (Finset.card_insert_le _ _).trans (by rw [Finset.card_image_of_injective _ (Option.some_injective _)])

lemma card_ThetaB_le_m (b : V) :
    (ThetaB G hG (T := T) (S := S) b).card ≤ (ST (T := T) (S := S)).card := by
  classical
  have hsub : ThetaB G hG (T := T) (S := S) b ⊆
      (Theta G hG (T := T) (S := S)).erase (tau G hG (T := T) (S := S) b) := by
    intro τ hτ
    rw [mem_ThetaB] at hτ
    obtain ⟨hne, v, rfl, _⟩ := hτ
    rw [Finset.mem_erase]
    exact ⟨hne, by unfold Theta; simp⟩
  have hmem : tau G hG (T := T) (S := S) b ∈ Theta G hG (T := T) (S := S) := by
    unfold Theta; simp
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hmem] at this
  have := card_Theta_le G hG (T := T) (S := S)
  omega

lemma card_ThetaB_le_cnt (b : V) :
    (ThetaB G hG (T := T) (S := S) b).card ≤
      ((ST (T := T) (S := S)).filter (fun f => psi G (G.tail f) < psi G b)).card := by
  classical
  set A := ST (T := T) (S := S)
  set Cb : Finset (Option E) := insert none ((A.filter (fun f => psi G (G.head f) < psi G b)).image some)
  set L0 := lastArc G (tau G hG (T := T) (S := S) b)
  have hmaps : Set.MapsTo (lastArc G) (ThetaB G hG (T := T) (S := S) b : Set (Finset E))
      (Cb.erase L0 : Finset (Option E)) := by
    intro τ hτ
    have hτ' := (mem_ThetaB G hG).1 hτ
    obtain ⟨hne, v, rfl, hv⟩ := hτ'
    rw [Finset.mem_coe, Finset.mem_erase]
    constructor
    · intro heq
      apply hne
      exact lastArc_injOn G hG (tau_mem_image G hG _) (tau_mem_image G hG _) heq
    · cases hl : lastArc G (tau G hG (T := T) (S := S) v) with
      | none => simp [Cb]
      | some f =>
        have h := lastArc_mem G hG hl
        simp only [Cb, Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
        right; exact ⟨f, ⟨h.1, by omega⟩, rfl⟩
  have hinj : Set.InjOn (lastArc G) (ThetaB G hG (T := T) (S := S) b : Set (Finset E)) := by
    intro τ1 h1 τ2 h2 heq
    have h1' := (mem_ThetaB G hG).1 h1
    have h2' := (mem_ThetaB G hG).1 h2
    obtain ⟨_, v1, rfl, _⟩ := h1'
    obtain ⟨_, v2, rfl, _⟩ := h2'
    exact lastArc_injOn G hG (tau_mem_image G hG _) (tau_mem_image G hG _) heq
  have hc := Finset.card_le_card_of_injOn (lastArc G) hmaps hinj
  refine hc.trans ?_
  have hCb : Cb.card ≤ (A.filter (fun f => psi G (G.head f) < psi G b)).card + 1 :=
    (Finset.card_insert_le _ _).trans
      (by rw [Finset.card_image_of_injective _ (Option.some_injective _)])
  have hsub : A.filter (fun f => psi G (G.head f) < psi G b) ⊆
      A.filter (fun f => psi G (G.tail f) < psi G b) := by
    intro f hf
    simp only [Finset.mem_filter] at hf ⊢
    exact ⟨hf.1, lt_trans (psi_lt_arc G hG f) hf.2⟩
  by_cases hL : L0 ∈ Cb
  · rw [Finset.card_erase_of_mem hL]
    have := Finset.card_le_card hsub
    omega
  · rw [Finset.erase_eq_of_notMem hL]
    -- L0 = some f0 with f0 ∈ A, psi head f0 = psi b
    cases hl : L0 with
    | none => exact absurd (by rw [hl]; simp [Cb]) hL
    | some f0 =>
      have h0 := lastArc_mem G hG hl
      have hnot : ¬ psi G (G.head f0) < psi G b := by
        intro hlt; apply hL; rw [hl]
        simp only [Cb, Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
        right; exact ⟨f0, ⟨h0.1, hlt⟩, rfl⟩
      have hss : A.filter (fun f => psi G (G.head f) < psi G b) ⊂
          A.filter (fun f => psi G (G.tail f) < psi G b) := by
        rw [Finset.ssubset_iff_of_subset hsub]
        refine ⟨f0, ?_, ?_⟩
        · simp only [Finset.mem_filter]
          exact ⟨h0.1, lt_of_lt_of_le (psi_lt_arc G hG f0) h0.2⟩
        · simp only [Finset.mem_filter, not_and]; intro _; exact hnot
      have := Finset.card_lt_card hss
      omega

/-- non-tree, non-`S` good arcs -/
noncomputable def Nset : Finset E := by
  classical exact Finset.univ.filter (fun e => Good G s t e ∧ e ∉ T ∧ e ∉ S)

lemma mem_Nset {e : E} : e ∈ Nset G (s := s) (t := t) (T := T) (S := S) ↔
    Good G s t e ∧ e ∉ T ∧ e ∉ S := by
  classical unfold Nset; simp

/-- end vertices -/
noncomputable def Vt : Finset V := insert t (S.image G.tail)

include hG hT hS in
lemma card_N_le_sum :
    (Nset G (s := s) (t := t) (T := T) (S := S)).card ≤
      ∑ b ∈ Vt G (t := t) (S := S), (ThetaB G hG (T := T) (S := S) b).card := by
  classical
  rw [← Finset.card_sigma]
  apply Finset.card_le_card_of_injOn
    (fun e => (⟨vt G (t := t) (S := S) e, tau G hG (T := T) (S := S) (G.tail e)⟩ :
      Σ _ : V, Finset E))
  · intro e he
    rw [Finset.mem_coe, mem_Nset] at he
    simp only [Finset.mem_coe, Finset.mem_sigma]
    have hv := vt_spec G (S := S) he.1
    constructor
    · unfold Vt
      rcases hv.1 with h | ⟨f, hf, hft⟩
      · rw [h]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨f, hf, hft⟩)
    · rw [mem_ThetaB]
      refine ⟨allowed_claim G hG hT hS he.1 he.2.1 he.2.2, G.tail e, rfl, ?_⟩
      exact lt_of_lt_of_le (psi_lt_arc G hG e) (psi_mono G ⟨_, (qp_spec G (S := S) he.1).1⟩)
  · intro e he e' he' heq
    rw [Finset.mem_coe, mem_Nset] at he he'
    simp only [Sigma.mk.injEq, heq_eq_eq] at heq
    exact inj_claim G hG hT hS he.1 he.2.1 he.2.2 he'.1 he'.2.1 he'.2.2 heq.2 heq.1

include hG hT hS in
lemma two_card_N_le :
    2 * (Nset G (s := s) (t := t) (T := T) (S := S)).card ≤
      2 * (S.filter (· ∉ T)).card * (ST (T := T) (S := S)).card +
        (ST (T := T) (S := S)).card * ((ST (T := T) (S := S)).card + 1) := by
  classical
  set A := ST (T := T) (S := S)
  set m := A.card
  set r := (S.filter (· ∉ T)).card
  set g : V → ℕ := fun b => (ThetaB G hG (T := T) (S := S) b).card
  set cnt : V → ℕ := fun b => (A.filter (fun f => psi G (G.tail f) < psi G b)).card
  have h1 := card_N_le_sum G hG hT hS
  set B1 := (S.filter (· ∉ T)).image G.tail
  set B2 := insert t (A.image G.tail)
  have hsubV : Vt G (t := t) (S := S) ⊆ B1 ∪ B2 := by
    intro b hb
    unfold Vt at hb
    rw [Finset.mem_insert, Finset.mem_image] at hb
    rcases hb with rfl | ⟨f, hf, rfl⟩
    · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    · by_cases hfT : f ∈ T
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
          (Finset.mem_image.2 ⟨f, (mem_ST).2 ⟨hf, hfT⟩, rfl⟩))
      · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨f, by simp [hf, hfT], rfl⟩)
  have h2 : ∑ b ∈ Vt G (t := t) (S := S), g b ≤ ∑ b ∈ B1, g b + ∑ b ∈ B2, g b := by
    calc ∑ b ∈ Vt G (t := t) (S := S), g b ≤ ∑ b ∈ B1 ∪ B2, g b :=
          Finset.sum_le_sum_of_subset hsubV
      _ ≤ ∑ b ∈ B1, g b + ∑ b ∈ B2, g b := by
          rw [← Finset.sum_union_inter]; exact Nat.le_add_right _ _
  have h3 : ∑ b ∈ B1, g b ≤ r * m := by
    calc ∑ b ∈ B1, g b ≤ ∑ b ∈ B1, m :=
          Finset.sum_le_sum (fun b _ => card_ThetaB_le_m G hG b)
      _ = B1.card * m := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ r * m := Nat.mul_le_mul_right _ Finset.card_image_le
  have h4 : ∑ b ∈ B2, g b ≤ m + ∑ f ∈ A, cnt (G.tail f) := by
    calc ∑ b ∈ B2, g b ≤ g t + ∑ b ∈ A.image G.tail, g b := sum_insert_le' _ _ _
      _ ≤ m + ∑ b ∈ A.image G.tail, cnt b := by
          gcongr with b hb
          · exact card_ThetaB_le_m G hG t
          · exact card_ThetaB_le_cnt G hG b
      _ ≤ m + ∑ f ∈ A, cnt (G.tail f) := by
          gcongr
          exact Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
  have h5 := pair_count A (fun f => psi G (G.tail f))
  have h6 : ∑ f ∈ A, cnt (G.tail f) = ∑ g ∈ A, (A.filter (fun f => psi G (G.tail f) <
      psi G (G.tail g))).card := rfl
  nlinarith

include hG hT hS hSg in
/-- main counting bound -/
lemma two_card_F_le :
    2 * (Fset G s t T).card ≤ (S.card + 1) * S.card := by
  classical
  have hsplit : Fset G s t T ⊆ Nset G (s := s) (t := t) (T := T) (S := S) ∪ S.filter (· ∉ T) := by
    intro e he
    rw [mem_Fset] at he
    by_cases heS : e ∈ S
    · exact Finset.mem_union_right _ (by simp [heS, he.2])
    · exact Finset.mem_union_left _ ((mem_Nset G).2 ⟨he.1, he.2, heS⟩)
  have hF := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
  have hN := two_card_N_le G hG hT hS
  have hmr : (ST (T := T) (S := S)).card + (S.filter (· ∉ T)).card = S.card := by
    have : ST (T := T) (S := S) = S.filter (· ∈ T) := by unfold ST; rfl
    rw [this]; exact Finset.card_filter_add_card_filter_not _
  set m := (ST (T := T) (S := S)).card
  set r := (S.filter (· ∉ T)).card
  rw [← hmr]
  have hr : r ≤ r * r := Nat.le_mul_self r
  nlinarith

end count

/-- **Upper bound of Theorem 4.6**: a flow-identifying set of size at most `|S|(|S|+1)/2`. -/
theorem upper (hG : G.IsDAG) (s t : V) (S : Finset E) (hS : IsIdentifying (G.Xpath s t) S) :
    ∃ F : Finset E, IsIdentifying (G.Xflow s t) F ∧ 2 * F.card ≤ (S.card + 1) * S.card := by
  classical
  obtain ⟨T, hT⟩ := exists_parentSet G s t
  set S0 := S.filter (fun f => Good G s t f)
  have hS0 : IsIdentifying (G.Xpath s t) S0 := by
    intro x hx x' hx' hne
    obtain ⟨e, he, hxe⟩ := hS x hx x' hx' hne
    refine ⟨e, ?_, hxe⟩
    rw [Finset.mem_filter]
    refine ⟨he, ?_⟩
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨P', hP', rfl⟩ := hx'
    by_contra hng
    apply hxe
    unfold Digraph.indicator
    have h1 : e ∉ P := fun h => hng (path_good G hP h)
    have h2 : e ∉ P' := fun h => hng (path_good G hP' h)
    simp [h1, h2]
  have hS0g : ∀ f ∈ S0, Good G s t f := fun f hf => (Finset.mem_filter.1 hf).2
  refine ⟨Fset G s t T, flow_identifying G hG hT, ?_⟩
  have := two_card_F_le G hG hT hS0 hS0g
  have hle : S0.card ≤ S.card := Finset.card_filter_le _ _
  calc 2 * (Fset G s t T).card ≤ (S0.card + 1) * S0.card := this
    _ ≤ (S.card + 1) * S.card := Nat.mul_le_mul (by omega) hle

end IC46


set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl

namespace IC46

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Digraph V E)

/-- incidence coefficient -/
noncomputable def coef (e : E) (v : V) : ℝ :=
  (if G.head e = v then 1 else 0) - (if G.tail e = v then 1 else 0)

lemma bal_eq_sum (x : E → ℝ) (v : V) : bal G x v = ∑ e, x e * coef G e v := by
  unfold bal coef
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro e _
  split_ifs <;> ring

lemma sum_coef (e : E) : ∑ v, coef G e v = 0 := by
  unfold coef
  rw [Finset.sum_sub_distrib]; simp

lemma sum_bal (x : E → ℝ) : ∑ v, bal G x v = 0 := by
  simp_rw [bal_eq_sum]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, sum_coef]

/-- the balance of the arcs of a nodup walk -/
lemma walk_coef_sum {u w : V} {l : List E} (h : IsWalk G u w l) (v : V) :
    (l.map (fun e => coef G e v)).sum = (if v = w then 1 else 0) - (if v = u then 1 else 0) := by
  induction l generalizing u with
  | nil => simp only [isWalk_nil] at h; subst h; simp
  | cons a l ih =>
    rw [isWalk_cons] at h
    rw [List.map_cons, List.sum_cons, ih h.2]
    unfold coef
    rw [← h.1]
    simp only [show (G.head a = v) ↔ (v = G.head a) from eq_comm,
      show (G.tail a = v) ↔ (v = G.tail a) from eq_comm]
    ring

lemma indicator_walk_mem (hG : G.IsDAG) {s t : V} {l : List E} (h : IsWalk G s t l) :
    Digraph.indicator l.toFinset ∈ G.Xflow s t := by
  classical
  rw [mem_Xflow_iff]
  refine ⟨fun e => by unfold Digraph.indicator; split_ifs <;> norm_num, fun v => ?_⟩
  rw [bal_eq_sum]
  have hnd := h.nodup G hG
  have : ∑ e, Digraph.indicator l.toFinset e * coef G e v = ∑ e ∈ l.toFinset, coef G e v := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e => e ∈ l.toFinset)]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    have h0 : ∑ e ∈ Finset.univ.filter (fun e => ¬ e ∈ l.toFinset),
        Digraph.indicator l.toFinset e * coef G e v = 0 := by
      apply Finset.sum_eq_zero; intro e he
      simp only [Finset.mem_filter] at he
      unfold Digraph.indicator; simp [he.2]
    rw [h0, add_zero]
    apply Finset.sum_congr rfl; intro e he
    unfold Digraph.indicator; simp [List.mem_toFinset.1 he]
  rw [this, List.sum_toFinset _ hnd, walk_coef_sum G h v]

/-- an everywhere positive unit flow when every arc is on an `s`-`t` walk -/
lemma exists_pos_flow (hG : G.IsDAG) {s t : V} (hgood : ∀ e, Good G s t e) [Nonempty E] :
    ∃ x ∈ G.Xflow s t, ∀ e, 0 < x e := by
  classical
  have hw : ∀ e, ∃ l, IsWalk G s t l ∧ e ∈ l := by
    intro e
    obtain ⟨l1, h1⟩ := (hgood e).1
    obtain ⟨l2, h2⟩ := (hgood e).2
    exact ⟨l1 ++ [e] ++ l2, (h1.append G (isWalk_single G)).append G h2, by simp⟩
  choose L hL using hw
  set N : ℝ := (Fintype.card E : ℝ)
  have hN : 0 < N := by simp [N, Fintype.card_pos]
  refine ⟨fun e' => (1 / N) * ∑ e, Digraph.indicator (L e).toFinset e', ?_, ?_⟩
  · rw [mem_Xflow_iff]
    refine ⟨fun e' => ?_, fun v => ?_⟩
    · apply mul_nonneg (by positivity)
      apply Finset.sum_nonneg; intro e _
      unfold Digraph.indicator; split_ifs <;> norm_num
    · rw [bal_eq_sum]
      have hb : ∀ e, ∑ e', Digraph.indicator (L e).toFinset e' * coef G e' v =
          (if v = t then 1 else 0) - (if v = s then 1 else 0) := by
        intro e
        have := ((mem_Xflow_iff G).1 (indicator_walk_mem G hG (hL e).1)).2 v
        rw [bal_eq_sum] at this; exact this
      have hre : ∑ e', (1 / N * ∑ e, Digraph.indicator (L e).toFinset e') * coef G e' v =
          ∑ e, (1 / N) * ∑ e', Digraph.indicator (L e).toFinset e' * coef G e' v := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro e _; apply Finset.sum_congr rfl; intro e' _; ring
      rw [hre]
      simp_rw [hb]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        show (Fintype.card E : ℝ) * (1 / N) = 1 from by simp only [N]; field_simp, one_mul]
  · intro e'
    apply mul_pos (by positivity)
    have h1 : Digraph.indicator (L e').toFinset e' = 1 := by
      unfold Digraph.indicator; simp [(hL e').2]
    calc (0:ℝ) < Digraph.indicator (L e').toFinset e' := by rw [h1]; norm_num
      _ ≤ ∑ e, Digraph.indicator (L e).toFinset e' :=
        Finset.single_le_sum (f := fun e => Digraph.indicator (L e).toFinset e')
          (fun e _ => by unfold Digraph.indicator; split_ifs <;> norm_num) (Finset.mem_univ e')

/-- lower bound for flow-identifying sets -/
lemma flow_ident_lower {s t : V} (x0 : E → ℝ) (hx0 : x0 ∈ G.Xflow s t) (hpos : ∀ e, 0 < x0 e)
    (v0 : V) (S' : Finset E) (hS' : IsIdentifying (G.Xflow s t) S') :
    Fintype.card E ≤ Fintype.card V - 1 + S'.card := by
  classical
  by_contra hlt
  push Not at hlt
  let L : (E → ℝ) →ₗ[ℝ] ({v // v ≠ v0} → ℝ) × (S' → ℝ) :=
    { toFun := fun d => (fun v => ∑ e, d e * coef G e v, fun e => d e)
      map_add' := by
        intro d d'
        ext v
        · simp [add_mul, Finset.sum_add_distrib]
        · simp
      map_smul' := by
        intro c d
        ext v
        · simp [Finset.mul_sum, mul_assoc]
        · simp }
  have hfr : Module.finrank ℝ (({v // v ≠ v0} → ℝ) × (S' → ℝ)) < Module.finrank ℝ (E → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card]
    have hcV : Fintype.card {v // v ≠ v0} = Fintype.card V - 1 := by
      rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ]
    rw [hcV]
    simp only [Fintype.card_coe]
    omega
  have hker := LinearMap.ker_ne_bot_of_finrank_lt hfr (f := L)
  obtain ⟨d, hd, hd0⟩ := (Submodule.ne_bot_iff _).1 hker
  rw [LinearMap.mem_ker] at hd
  have hd1 : ∀ v, v ≠ v0 → ∑ e, d e * coef G e v = 0 := by
    intro v hv
    have := congrArg Prod.fst hd
    exact congrFun this ⟨v, hv⟩
  have hd2 : ∀ e ∈ S', d e = 0 := by
    intro e he
    have := congrArg Prod.snd hd
    exact congrFun this ⟨e, he⟩
  have hbal : ∀ v, bal G d v = 0 := by
    have hsum := sum_bal G d
    intro v
    by_cases hv : v = v0
    · subst hv
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at hsum
      have : ∑ x ∈ Finset.univ.erase v, bal G d x = 0 := by
        apply Finset.sum_eq_zero; intro x hx
        rw [bal_eq_sum]; exact hd1 x (Finset.ne_of_mem_erase hx)
      linarith
    · rw [bal_eq_sum]; exact hd1 v hv
  -- perturb
  have hEne : Nonempty E := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact hd0 (funext fun e => isEmptyElim e)
  obtain ⟨emin, -, hemin⟩ := Finset.exists_min_image Finset.univ x0 Finset.univ_nonempty
  set δ := x0 emin
  have hδ : 0 < δ := hpos emin
  set M : ℝ := ∑ e, |d e| + 1
  have hM : 0 < M := by positivity
  set ε : ℝ := δ / M
  have hε : 0 < ε := by positivity
  have hx0' := (mem_Xflow_iff G).1 hx0
  have hx1 : x0 + ε • d ∈ G.Xflow s t := by
    rw [mem_Xflow_iff]
    refine ⟨fun e => ?_, fun v => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : |d e| ≤ M := by
        have := Finset.single_le_sum (f := fun e => |d e|) (fun e _ => abs_nonneg _)
          (Finset.mem_univ e)
        simp only [M]; linarith
      have h2 : ε * |d e| ≤ δ := by
        calc ε * |d e| ≤ ε * M := mul_le_mul_of_nonneg_left h1 hε.le
          _ = δ := by simp only [ε]; field_simp
      have h3 : -(ε * |d e|) ≤ ε * d e := by
        rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) hε.le
      have h4 := hemin e (Finset.mem_univ e)
      linarith
    · have h5 := hx0'.2 v
      rw [bal_eq_sum] at h5 ⊢
      have := hbal v
      rw [bal_eq_sum] at this
      have e1 : ∑ e, (x0 + ε • d) e * coef G e v =
          ∑ e, x0 e * coef G e v + ε * ∑ e, d e * coef G e v := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro e _
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [e1, this, mul_zero, add_zero]
      exact h5
  obtain ⟨e, heS, hne⟩ := hS' _ hx1 _ hx0 (by
    intro h
    have : ε • d = 0 := by
      have := congrArg (fun y => y - x0) h
      simpa using this
    rcases smul_eq_zero.1 this with h' | h'
    · exact hε.ne' h'
    · exact hd0 h')
  apply hne
  simp [hd2 e heS]

/-- a potential strictly increasing along arcs forces a DAG -/
lemma isDAG_of_potential (φ : V → ℕ) (hφ : ∀ e, φ (G.tail e) < φ (G.head e)) : G.IsDAG := by
  rintro C ⟨m, v, a, _, ha, _⟩
  have key : ∀ i : ℕ, (hi : i ≤ m) → φ (v 0) + i ≤ φ (v ⟨i, by omega⟩) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := (ha ⟨i, by omega⟩)
      have h3 := hφ (a ⟨i, by omega⟩)
      rw [h2.1, h2.2] at h3
      have hv : ((⟨i, by omega⟩ : Fin (m+1)) + 1) = ⟨i + 1, by omega⟩ := by
        ext; rw [Fin.val_add_one_of_lt']; simp; omega
      rw [hv] at h3
      omega
  have h1 := key m le_rfl
  have h2 := ha (Fin.last m)
  have h3 := hφ (a (Fin.last m))
  rw [h2.1, h2.2] at h3
  have hv : (Fin.last m + 1 : Fin (m+1)) = 0 := Fin.last_add_one m
  rw [hv] at h3
  have : (⟨m, by omega⟩ : Fin (m+1)) = Fin.last m := rfl
  rw [this] at h1
  omega

/-- existence of minimum identifying sets -/
lemma exists_min_identifying (X : Set (E → ℝ)) : ∃ S, IsMinIdentifying X S := by
  classical
  have hne : (Finset.univ.filter (fun S : Finset E => IsIdentifying X S)).Nonempty := by
    refine ⟨Finset.univ, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro x _ x' _ hne
    obtain ⟨e, he⟩ : ∃ e, x e ≠ x' e := by
      by_contra h; push Not at h; exact hne (funext h)
    exact ⟨e, Finset.mem_univ _, he⟩
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hmin
  exact ⟨S, hS, hmin⟩

/-- **Theorem 4.6, first part.** -/
theorem part1 (hG : G.IsDAG) (s t : V) (S S' : Finset E)
    (hS : IsMinIdentifying (G.Xpath s t) S) (hS' : IsMinIdentifying (G.Xflow s t) S') :
    2 * S'.card ≤ (S.card + 1) * S.card := by
  obtain ⟨F, hF, hFc⟩ := upper G hG s t S hS.1
  have := hS'.2 F hF
  omega

end IC46


set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl

namespace IC46

section walkfacts
variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (G : Digraph V E)

lemma end_mem_verts {u w : V} {l : List E} (h : IsWalk G u w l) : w ∈ verts G u l := by
  induction l generalizing u with
  | nil => simp only [isWalk_nil] at h; subst h; simp [verts]
  | cons a l ih =>
    rw [isWalk_cons] at h
    have := ih h.2
    simp only [verts, List.map_cons, List.mem_cons] at this ⊢
    rcases this with h1 | h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)

lemma tail_mem_verts {u w : V} {l : List E} (h : IsWalk G u w l) {a : E} (ha : a ∈ l) :
    G.tail a ∈ verts G u l := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  rw [h.getElem_verts G i hi]
  exact List.getElem_mem _

lemma head_mem_verts {u : V} {l : List E} {a : E} (ha : a ∈ l) : G.head a ∈ verts G u l := by
  simp only [verts, List.mem_cons, List.mem_map]
  exact Or.inr ⟨a, ha, rfl⟩

lemma exists_in_arc {u w : V} {l : List E} {v : V} (hv : v ∈ verts G u l) (hvu : v ≠ u) :
    ∃ a ∈ l, G.head a = v := by
  simp only [verts, List.mem_cons, List.mem_map] at hv
  rcases hv with h | h
  · exact absurd h hvu
  · exact h

lemma exists_out_arc {u w : V} {l : List E} (h : IsWalk G u w l) {v : V}
    (hv : v ∈ verts G u l) (hvw : v ≠ w) : ∃ a ∈ l, G.tail a = v := by
  induction l generalizing u with
  | nil =>
    simp only [isWalk_nil] at h; subst h
    simp [verts] at hv; exact absurd hv hvw
  | cons a l ih =>
    rw [isWalk_cons] at h
    simp only [verts, List.map_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨a, by simp, h.1⟩
    · have : v ∈ verts G (G.head a) l := by
        simp only [verts, List.mem_cons]; exact hv
      obtain ⟨b, hb, hbv⟩ := ih h.2 this
      exact ⟨b, List.mem_cons_of_mem _ hb, hbv⟩

lemma pairwise_pot (φ : V → ℕ) (hφ : ∀ e, φ (G.tail e) < φ (G.head e)) {u w : V} {l : List E}
    (h : IsWalk G u w l) : (verts G u l).Pairwise (fun x y => φ x < φ y) := by
  induction l generalizing u with
  | nil => simp [verts]
  | cons a l ih =>
    rw [isWalk_cons] at h
    have ih' := ih h.2
    simp only [verts, List.map_cons] at ih' ⊢
    rw [List.pairwise_cons]
    refine ⟨?_, ih'⟩
    intro y hy
    rw [← h.1]
    have hle : φ (G.head a) ≤ φ y := by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact le_rfl
      · have hy' : y ∈ verts G (G.head a) l := by simp [verts, hy]
        rw [List.pairwise_iff_getElem] at ih'
        have hmem : y ∈ G.head a :: l.map G.head := by simpa [verts] using hy'
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
        cases j with
        | zero => simp
        | succ j =>
          have := ih' 0 (j+1) (by simp) hj (by omega)
          simp only [List.getElem_cons_zero] at this
          exact this.le
    exact lt_of_lt_of_le (hφ a) hle

lemma walk_eq_of_heads (hinj : ∀ e e', G.tail e = G.tail e' → G.head e = G.head e' → e = e') :
    ∀ {u w w' : V} {l l' : List E}, IsWalk G u w l → IsWalk G u w' l' →
      l.map G.head = l'.map G.head → l = l' := by
  intro u w w' l
  induction l generalizing u with
  | nil => intro l' _ _ hm; simp at hm; exact hm.symm
  | cons a l ih =>
    intro l' h h' hm
    cases l' with
    | nil => simp at hm
    | cons a' l' =>
      rw [isWalk_cons] at h h'
      simp only [List.map_cons, List.cons.injEq] at hm
      have haa : a = a' := hinj a a' (h.1.trans h'.1.symm) hm.1
      subst haa
      rw [ih h.2 h'.2 hm.2]

end walkfacts

/-! ### The tight instance -/

def ArcPred (k : ℕ) (p : Fin (2 * k + 2) × Fin (2 * k + 2)) : Prop :=
  (p.1.val % 2 = 0 ∧ p.2.val % 2 = 1 ∧ p.1.val < p.2.val) ∨
    (p.1.val % 2 = 1 ∧ p.2.val = p.1.val + 1 ∧ p.2.val ≤ 2 * k)

instance (k : ℕ) : DecidablePred (ArcPred k) := fun p => by unfold ArcPred; infer_instance

def arcSet (k : ℕ) : Finset (Fin (2 * k + 2) × Fin (2 * k + 2)) := Finset.univ.filter (ArcPred k)

noncomputable def arcs (k : ℕ) : List (Fin (2 * k + 2) × Fin (2 * k + 2)) := (arcSet k).toList

noncomputable def Gk (k : ℕ) : Digraph (Fin (2 * k + 2)) (Fin (arcs k).length) :=
  ⟨fun e => ((arcs k).get e).1, fun e => ((arcs k).get e).2⟩

variable (k : ℕ)

lemma Gk_pred (e : Fin (arcs k).length) : ArcPred k ((Gk k).tail e, (Gk k).head e) := by
  have hm : (arcs k).get e ∈ arcSet k := by
    rw [← Finset.mem_toList]; exact List.get_mem _ _
  unfold arcSet at hm
  rw [Finset.mem_filter] at hm
  exact hm.2

lemma Gk_inj (e e' : Fin (arcs k).length) (h1 : (Gk k).tail e = (Gk k).tail e')
    (h2 : (Gk k).head e = (Gk k).head e') : e = e' := by
  have : (arcs k).get e = (arcs k).get e' := Prod.ext h1 h2
  exact (List.Nodup.get_inj_iff (Finset.nodup_toList _)).1 this

lemma Gk_surj (p : Fin (2 * k + 2) × Fin (2 * k + 2)) (hp : ArcPred k p) :
    ∃ e, (Gk k).tail e = p.1 ∧ (Gk k).head e = p.2 := by
  have hm : p ∈ arcs k := by
    unfold arcs; rw [Finset.mem_toList]; unfold arcSet; simp [hp]
  obtain ⟨e, he⟩ := List.mem_iff_get.1 hm
  refine ⟨e, ?_, ?_⟩
  · show ((arcs k).get e).1 = p.1; rw [he]
  · show ((arcs k).get e).2 = p.2; rw [he]

lemma Gk_pred' (e : Fin (arcs k).length) :
    (((Gk k).tail e).val % 2 = 0 ∧ ((Gk k).head e).val % 2 = 1 ∧
        ((Gk k).tail e).val < ((Gk k).head e).val) ∨
      (((Gk k).tail e).val % 2 = 1 ∧ ((Gk k).head e).val = ((Gk k).tail e).val + 1 ∧
        ((Gk k).head e).val ≤ 2 * k) := Gk_pred k e

lemma arcPred_mk (a b : Fin (2 * k + 2)) : ArcPred k (a, b) ↔
    ((a.val % 2 = 0 ∧ b.val % 2 = 1 ∧ a.val < b.val) ∨
      (a.val % 2 = 1 ∧ b.val = a.val + 1 ∧ b.val ≤ 2 * k)) := Iff.rfl

lemma Gk_lt (e : Fin (arcs k).length) : ((Gk k).tail e).val < ((Gk k).head e).val := by
  rcases Gk_pred' k e with h | h <;> omega

lemma Gk_dag : (Gk k).IsDAG := isDAG_of_potential _ (fun v => v.val) (Gk_lt k)

def sk : Fin (2 * k + 2) := ⟨0, by omega⟩
def tk : Fin (2 * k + 2) := ⟨2 * k + 1, by omega⟩

lemma Gk_reach : ∀ (d : ℕ) (u w : Fin (2 * k + 2)), w.val = u.val + d → Reach (Gk k) u w := by
  intro d
  induction d with
  | zero => intro u w h; have : u = w := Fin.ext (by omega); subst this; exact Reach.refl _ _
  | succ d ih =>
    intro u w h
    have hu1 : u.val + 1 < 2 * k + 2 := by omega
    obtain ⟨e, he1, he2⟩ := Gk_surj k (u, ⟨u.val + 1, hu1⟩) (by
      rw [arcPred_mk]
      rcases Nat.mod_two_eq_zero_or_one u.val with h0 | h0
      · left
        exact ⟨h0, show (u.val + 1) % 2 = 1 by omega, show u.val < u.val + 1 by omega⟩
      · right
        exact ⟨h0, rfl, show u.val + 1 ≤ 2 * k by omega⟩)
    have h1 : Reach (Gk k) u ⟨u.val + 1, hu1⟩ := by
      have := Reach.arc (Gk k) e; rw [he1, he2] at this; exact this
    exact h1.trans _ (ih _ _ (by simp; omega))

lemma Gk_good (e : Fin (arcs k).length) : Good (Gk k) (sk k) (tk k) e := by
  constructor
  · exact Gk_reach k ((Gk k).tail e).val _ _ (by simp [sk])
  · have := ((Gk k).head e).2
    exact Gk_reach k (2 * k + 1 - ((Gk k).head e).val) _ _ (by simp [tk]; omega)

/-- the identifying set `{e_1, …, e_k}` -/
noncomputable def S0 : Finset (Fin (arcs k).length) :=
  Finset.univ.filter (fun e => ((Gk k).tail e).val % 2 = 1)

lemma S0_card : (S0 k).card = k := by
  classical
  have hp : ∀ i : Fin k, ArcPred k (⟨2 * i.val + 1, by omega⟩, ⟨2 * i.val + 2, by omega⟩) := by
    intro i; rw [arcPred_mk]; right
    exact ⟨show (2 * i.val + 1) % 2 = 1 by omega, show 2 * i.val + 2 = 2 * i.val + 1 + 1 by omega,
      show 2 * i.val + 2 ≤ 2 * k by omega⟩
  choose f hf using fun i : Fin k => Gk_surj k _ (hp i)
  have hfinj : Function.Injective f := by
    intro i j hij
    have := (hf i).1; rw [hij, (hf j).1] at this
    ext; simp at this; omega
  have : S0 k = Finset.univ.image f := by
    ext e
    simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro he
      rcases Gk_pred' k e with h | h
      · omega
      · obtain ⟨h1, h2, h3⟩ := h
        refine ⟨⟨((Gk k).tail e).val / 2, by omega⟩, ?_⟩
        apply Gk_inj
        · rw [(hf _).1]; ext; simp only [Fin.val_mk]; omega
        · rw [(hf _).2]; ext; simp only [Fin.val_mk]; omega
    · rintro ⟨i, rfl⟩
      rw [(hf i).1]; simp only [Fin.val_mk]; omega
  rw [this, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]

lemma verts_char {l : List (Fin (arcs k).length)} (h : IsWalk (Gk k) (sk k) (tk k) l)
    (v : Fin (2 * k + 2)) :
    v ∈ verts (Gk k) (sk k) l ↔
      v = sk k ∨ v = tk k ∨ ∃ f ∈ l, f ∈ S0 k ∧ ((Gk k).tail f = v ∨ (Gk k).head f = v) := by
  constructor
  · intro hv
    by_cases hs : v = sk k
    · exact Or.inl hs
    by_cases ht : v = tk k
    · exact Or.inr (Or.inl ht)
    right; right
    rcases Nat.mod_two_eq_zero_or_one v.val with h0 | h0
    · obtain ⟨a, ha, hav⟩ := exists_in_arc (Gk k) (w := tk k) hv hs
      refine ⟨a, ha, ?_, Or.inr hav⟩
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Gk_pred' k a with h1 | h1
      · rw [hav] at h1; omega
      · exact h1.1
    · obtain ⟨a, ha, hav⟩ := exists_out_arc (Gk k) h hv ht
      refine ⟨a, ha, ?_, Or.inl hav⟩
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hav]; exact h0
  · rintro (rfl | rfl | ⟨f, hf, _, hft | hfh⟩)
    · simp [verts]
    · exact end_mem_verts _ h
    · rw [← hft]; exact tail_mem_verts _ h hf
    · rw [← hfh]; exact head_mem_verts _ hf

lemma S0_identifying : IsIdentifying ((Gk k).Xpath (sk k) (tk k)) (S0 k) := by
  classical
  rintro x ⟨P, hP, rfl⟩ x' ⟨P', hP', rfl⟩ hne
  by_contra hcon
  push Not at hcon
  apply hne
  obtain ⟨l, hl, rfl⟩ := IsPath.walk _ hP
  obtain ⟨l', hl', rfl⟩ := IsPath.walk _ hP'
  have htr : ∀ f ∈ S0 k, f ∈ l ↔ f ∈ l' := by
    intro f hf
    have := hcon f hf
    unfold Digraph.indicator at this
    by_cases h1 : f ∈ l <;> by_cases h2 : f ∈ l' <;> simp_all
  have hverts : ∀ v, v ∈ verts (Gk k) (sk k) l ↔ v ∈ verts (Gk k) (sk k) l' := by
    intro v
    rw [verts_char k hl, verts_char k hl']
    constructor
    · rintro (h | h | ⟨f, hf, hS, h3⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨f, (htr f hS).1 hf, hS, h3⟩)
    · rintro (h | h | ⟨f, hf, hS, h3⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨f, (htr f hS).2 hf, hS, h3⟩)
  have hp1 := pairwise_pot (Gk k) (fun v => v.val) (Gk_lt k) hl
  have hp2 := pairwise_pot (Gk k) (fun v => v.val) (Gk_lt k) hl'
  have hperm : (verts (Gk k) (sk k) l).Perm (verts (Gk k) (sk k) l') := by
    rw [List.perm_ext_iff_of_nodup]
    · exact hverts
    · exact hp1.imp (fun h1 => by intro heq; rw [heq] at h1; exact lt_irrefl _ h1)
    · exact hp2.imp (fun h1 => by intro heq; rw [heq] at h1; exact lt_irrefl _ h1)
  have heq : verts (Gk k) (sk k) l = verts (Gk k) (sk k) l' := by
    exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _))
      hp1 hp2 hperm
  simp only [verts, List.cons.injEq, true_and] at heq
  rw [walk_eq_of_heads (Gk k) (Gk_inj k) hl hl' heq]

/-- lower bound on the number of arcs -/
lemma arcs_length_ge : (k + 2) * (k + 1) + 2 * k ≤ 2 * (arcs k).length := by
  classical
  have hlen : (arcs k).length = (arcSet k).card := Finset.length_toList _
  let fA : {p : Fin (k + 1) × Fin (k + 1) // p.1 ≤ p.2} → Fin (2 * k + 2) × Fin (2 * k + 2) :=
    fun p => (⟨2 * p.1.1.val, by omega⟩, ⟨2 * p.1.2.val + 1, by omega⟩)
  let fE : Fin k → Fin (2 * k + 2) × Fin (2 * k + 2) :=
    fun i => (⟨2 * i.val + 1, by omega⟩, ⟨2 * i.val + 2, by omega⟩)
  have hA : Function.Injective fA := by
    intro p q h
    simp only [fA, Prod.mk.injEq, Fin.mk.injEq] at h
    apply Subtype.ext; ext <;> omega
  have hE : Function.Injective fE := by
    intro i j h
    simp only [fE, Prod.mk.injEq, Fin.mk.injEq] at h
    ext; omega
  have hsub : Finset.univ.image fA ∪ Finset.univ.image fE ⊆ arcSet k := by
    intro p hp
    simp only [arcSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Finset.mem_union.1 hp with hp | hp
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hp
      have hq : q.1.1.val ≤ q.1.2.val := q.2
      show ArcPred k (⟨2 * q.1.1.val, _⟩, ⟨2 * q.1.2.val + 1, _⟩)
      rw [arcPred_mk]; left
      exact ⟨show (2 * q.1.1.val) % 2 = 0 by omega, show (2 * q.1.2.val + 1) % 2 = 1 by omega,
        show 2 * q.1.1.val < 2 * q.1.2.val + 1 by omega⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
      show ArcPred k (⟨2 * i.val + 1, _⟩, ⟨2 * i.val + 2, _⟩)
      rw [arcPred_mk]; right
      exact ⟨show (2 * i.val + 1) % 2 = 1 by omega, show 2 * i.val + 2 = 2 * i.val + 1 + 1 by omega,
        show 2 * i.val + 2 ≤ 2 * k by omega⟩
  have hdisj : Disjoint (Finset.univ.image fA) (Finset.univ.image fE) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hp'
    have := congrArg (fun p => p.1.val) hi
    simp only [fA, fE, Fin.val_mk] at this
    omega
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hA,
    Finset.card_image_of_injective _ hE, Finset.card_univ, Finset.card_univ, Fintype.card_fin] at h1
  have hsym : Fintype.card {p : Fin (k + 1) × Fin (k + 1) // p.1 ≤ p.2} = (k + 2).choose 2 := by
    rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin (k + 1))), Sym2.card, Fintype.card_fin]
  rw [hsym] at h1
  have hc : 2 * (k + 2).choose 2 = (k + 2) * (k + 1) := by
    rw [Nat.choose_two_right]
    have : 2 ∣ (k + 2) * (k + 2 - 1) := by
      rw [show k + 2 - 1 = k + 1 by omega]
      exact (Nat.even_mul_succ_self (k + 1)).two_dvd |> fun h => by
        rw [mul_comm]; exact h
    rw [Nat.mul_div_cancel' this]; rw [show k + 2 - 1 = k + 1 by omega]
  omega

/-- **Theorem 4.6, second part**: tightness. -/
theorem part2 : ∃ (n m : ℕ) (G : Digraph (Fin n) (Fin m)) (s t : Fin n) (S S' : Finset (Fin m)),
    G.IsDAG ∧ IsMinIdentifying (G.Xpath s t) S ∧ IsMinIdentifying (G.Xflow s t) S' ∧
      S.card = k ∧ 2 * S'.card = (S.card + 1) * S.card := by
  classical
  obtain ⟨S, hS⟩ := exists_min_identifying ((Gk k).Xpath (sk k) (tk k))
  obtain ⟨S', hS'⟩ := exists_min_identifying ((Gk k).Xflow (sk k) (tk k))
  refine ⟨2 * k + 2, (arcs k).length, Gk k, sk k, tk k, S, S', Gk_dag k, hS, hS', ?_⟩
  have h1 := part1 (Gk k) (Gk_dag k) (sk k) (tk k) S S' hS hS'
  have h2 : S.card ≤ k := (hS.2 _ (S0_identifying k)).trans (S0_card k).le
  have hne : Nonempty (Fin (arcs k).length) := by
    obtain ⟨e, -⟩ := Gk_surj k (⟨0, by omega⟩, ⟨1, by omega⟩) (by left; simp)
    exact ⟨e⟩
  obtain ⟨x0, hx0, hpos⟩ := exists_pos_flow (Gk k) (Gk_dag k) (Gk_good k)
  have h3 := flow_ident_lower (Gk k) x0 hx0 hpos (sk k) S' hS'.1
  have h4 := arcs_length_ge k
  simp only [Fintype.card_fin] at h3
  have h5 : k * (k + 1) ≤ 2 * S'.card := by
    have : 2 * (arcs k).length ≤ 2 * (2 * k + 1) + 2 * S'.card := by omega
    nlinarith
  have h6 : S.card = k := by
    by_contra hne'
    have hlt : S.card < k := lt_of_le_of_ne h2 hne'
    have : (S.card + 1) * S.card < (k + 1) * k := by
      calc (S.card + 1) * S.card < (S.card + 1) * k := by
            apply Nat.mul_lt_mul_of_pos_left hlt; omega
        _ ≤ (k + 1) * k := by apply Nat.mul_le_mul_right; omega
    nlinarith
  refine ⟨h6, ?_⟩
  rw [h6] at h1 ⊢
  nlinarith

end IC46


open IdentifyControl in
theorem solution :
    (∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
        (G : Digraph V E), G.IsDAG → ∀ (s t : V) (S S' : Finset E),
        IsMinIdentifying (G.Xpath s t) S → IsMinIdentifying (G.Xflow s t) S' →
          2 * S'.card ≤ (S.card + 1) * S.card) ∧
    ∀ k : ℕ, ∃ (n m : ℕ) (G : Digraph (Fin n) (Fin m)) (s t : Fin n) (S S' : Finset (Fin m)),
      G.IsDAG ∧ IsMinIdentifying (G.Xpath s t) S ∧ IsMinIdentifying (G.Xflow s t) S' ∧
        S.card = k ∧ 2 * S'.card = (S.card + 1) * S.card :=
  ⟨fun G hG s t S S' hS hS' => IC46.part1 G hG s t S S' hS hS', IC46.part2⟩
