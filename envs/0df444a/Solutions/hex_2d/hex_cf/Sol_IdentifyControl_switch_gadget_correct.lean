-- Prove2me | solution 1 for IdentifyControl.switch_gadget_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:31:45.231819+00:00
-- url     : https://prove2.me/submissions/82cec6f5-ca25-42eb-8a90-161cf09cf9f2

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_23.hex_27.Def_IdentifyControl_BundleGadget
import Definitions.hex_2f.hex_56.Def_IdentifyControl_SwitchGadget

set_option autoImplicit false

-- ===== Solutions/IC46A.lean =====
section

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

end

-- ===== Solutions/IC411A.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl

namespace IC411

open IC46

section general

variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (G : Digraph V E)

lemma isPath_of_walk {u w : V} {l : List E} (h : IsWalk G u w l) (hnd : (verts G u l).Nodup) :
    G.IsPath u w l.toFinset := by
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

lemma isPath_iff {u w : V} {P : Finset E} :
    G.IsPath u w P ↔ ∃ l, IsWalk G u w l ∧ (verts G u l).Nodup ∧ l.toFinset = P := by
  constructor
  · rintro ⟨m, v, a, hinj, hv0, hvl, ha, rfl⟩
    refine ⟨List.ofFn a, ?_, ?_, ?_⟩
    · rw [← hv0, ← hvl]; exact isWalk_ofFn G m v a ha
    · have : verts G u (List.ofFn a) = List.ofFn v := by
        rw [List.ofFn_succ, verts, List.map_ofFn, hv0]
        congr 1
        congr 1
        funext i
        simp [Function.comp, (ha i).2]
      rw [this]; exact List.nodup_ofFn.mpr hinj
    · ext e; simp [List.mem_ofFn]
  · rintro ⟨l, hw, hnd, rfl⟩; exact isPath_of_walk G hw hnd

/-- identifying sets for `X^path`, phrased with arc sets -/
def Ident (s t : V) (S : Finset E) : Prop :=
  ∀ P Q, G.IsPath s t P → G.IsPath s t Q → P ≠ Q → ∃ e ∈ S, ¬ (e ∈ P ↔ e ∈ Q)

lemma indicator_ne_iff (P Q : Finset E) (e : E) :
    Digraph.indicator P e ≠ Digraph.indicator Q e ↔ ¬ (e ∈ P ↔ e ∈ Q) := by
  unfold Digraph.indicator
  by_cases hP : e ∈ P <;> by_cases hQ : e ∈ Q <;> simp [hP, hQ]

lemma indicator_inj {P Q : Finset E} (h : Digraph.indicator P = Digraph.indicator Q) : P = Q := by
  ext e
  have := (indicator_ne_iff P Q e).not.1 (by rw [h]; simp)
  tauto

lemma ident_iff (s t : V) (S : Finset E) : IsIdentifying (G.Xpath s t) S ↔ Ident G s t S := by
  constructor
  · intro h P Q hP hQ hne
    obtain ⟨e, he, hx⟩ := h _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ (fun h' => hne (indicator_inj h'))
    exact ⟨e, he, (indicator_ne_iff P Q e).1 hx⟩
  · rintro h _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ hne
    obtain ⟨e, he, hx⟩ := h P Q hP hQ (fun h' => hne (by rw [h']))
    exact ⟨e, he, (indicator_ne_iff P Q e).2 hx⟩

section transport

variable {E₂ : Type} [DecidableEq E₂] (G₂ : Digraph V E₂) (f : E ≃ E₂)
  (ht : ∀ x, G₂.tail (f x) = G.tail x) (hh : ∀ x, G₂.head (f x) = G.head x)
include ht hh

lemma isPath_map {u w : V} {P : Finset E} :
    G₂.IsPath u w (P.map f.toEmbedding) ↔ G.IsPath u w P := by
  constructor
  · rintro ⟨m, v, a, hinj, hv0, hvl, ha, hP⟩
    refine ⟨m, v, fun i => f.symm (a i), hinj, hv0, hvl, ?_, ?_⟩
    · intro i
      have h1 := ht (f.symm (a i)); have h2 := hh (f.symm (a i))
      simp only [Equiv.apply_symm_apply] at h1 h2
      rw [← h1, ← h2]; exact ha i
    · ext e
      have := congrArg (fun F => f e ∈ F) hP
      simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_image,
        Finset.mem_univ, true_and, eq_iff_iff] at this
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rw [this]
      constructor
      · rintro ⟨i, hi⟩; exact ⟨i, by rw [hi]; simp⟩
      · rintro ⟨i, hi⟩; exact ⟨i, by rw [← hi]; simp⟩
  · rintro ⟨m, v, a, hinj, hv0, hvl, ha, rfl⟩
    refine ⟨m, v, fun i => f (a i), hinj, hv0, hvl, ?_, ?_⟩
    · intro i; rw [ht, hh]; exact ha i
    · ext e; simp [Finset.mem_map_equiv]
      constructor
      · rintro ⟨i, hi⟩; exact ⟨i, by rw [hi]; simp⟩
      · rintro ⟨i, hi⟩; exact ⟨i, by rw [← hi]; simp⟩

lemma ident_map (s t : V) (S : Finset E) :
    Ident G₂ s t (S.map f.toEmbedding) ↔ Ident G s t S := by
  constructor
  · intro h P Q hP hQ hne
    obtain ⟨e₂, he₂, hx⟩ := h (P.map f.toEmbedding) (Q.map f.toEmbedding)
      ((isPath_map G G₂ f ht hh).2 hP) ((isPath_map G G₂ f ht hh).2 hQ)
      (fun h' => hne (Finset.map_injective _ h'))
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 he₂
    refine ⟨e, he, ?_⟩
    simpa [Finset.mem_map_equiv] using hx
  · intro h P₂ Q₂ hP hQ hne
    have eP : P₂ = (P₂.map f.symm.toEmbedding).map f.toEmbedding := by
      ext x; simp [Finset.mem_map_equiv]
    have eQ : Q₂ = (Q₂.map f.symm.toEmbedding).map f.toEmbedding := by
      ext x; simp [Finset.mem_map_equiv]
    rw [eP] at hP; rw [eQ] at hQ
    obtain ⟨e, he, hx⟩ := h _ _ ((isPath_map G G₂ f ht hh).1 hP) ((isPath_map G G₂ f ht hh).1 hQ)
      (fun h' => hne (by rw [eP, eQ, h']))
    refine ⟨f e, Finset.mem_map_of_mem _ he, ?_⟩
    simpa [Finset.mem_map_equiv] using hx

end transport

/-! Local structure of a walk with distinct vertices. -/

lemma walk_tails {u w : V} {l : List E} (h : IsWalk G u w l) :
    l.map G.tail = (verts G u l).dropLast := by
  induction l generalizing u with
  | nil => simp [verts]
  | cons a l ih =>
    rw [isWalk_cons] at h
    have := ih h.2
    show G.tail a :: l.map G.tail = (u :: (G.head a :: l.map G.head)).dropLast
    rw [List.dropLast_cons_of_ne_nil (by simp), this, h.1]
    rfl

lemma uniq_tail {u w : V} {l : List E} (h : IsWalk G u w l) (hnd : (verts G u l).Nodup)
    {a b : E} (ha : a ∈ l) (hb : b ∈ l) (hab : G.tail a = G.tail b) : a = b := by
  have : (l.map G.tail).Nodup := by
    rw [walk_tails G h]; exact hnd.sublist (List.dropLast_sublist _)
  exact List.inj_on_of_nodup_map this ha hb hab

lemma uniq_head {u : V} {l : List E} (hnd : (verts G u l).Nodup)
    {a b : E} (ha : a ∈ l) (hb : b ∈ l) (hab : G.head a = G.head b) : a = b := by
  have : (l.map G.head).Nodup := by
    simp only [verts, List.nodup_cons] at hnd; exact hnd.2
  exact List.inj_on_of_nodup_map this ha hb hab

lemma succ_arc {u w : V} {l : List E} (h : IsWalk G u w l) {a : E} (ha : a ∈ l)
    (hw : G.head a ≠ w) : ∃ b ∈ l, G.tail b = G.head a := by
  induction l generalizing u with
  | nil => simp at ha
  | cons c l ih =>
    rw [isWalk_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · cases l with
      | nil => exact absurd h.2 hw
      | cons d l =>
        rw [isWalk_cons] at h
        exact ⟨d, by simp, h.2.1⟩
    · obtain ⟨b, hb, hb'⟩ := ih h.2 ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hb'⟩

lemma pred_arc {u w : V} {l : List E} (h : IsWalk G u w l) {a : E} (ha : a ∈ l)
    (hu : G.tail a ≠ u) : ∃ b ∈ l, G.head b = G.tail a := by
  induction l generalizing u with
  | nil => simp at ha
  | cons c l ih =>
    rw [isWalk_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact absurd h.1 hu
    · by_cases hc : G.tail a = G.head c
      · exact ⟨c, by simp, hc.symm⟩
      · obtain ⟨b, hb, hb'⟩ := ih h.2 ha hc
        exact ⟨b, List.mem_cons_of_mem _ hb, hb'⟩

lemma noLoop {u w : V} {l : List E} (h : IsWalk G u w l) (hnd : (verts G u l).Nodup) :
    ∀ a ∈ l, G.tail a ≠ G.head a := by
  induction l generalizing u with
  | nil => simp
  | cons c l ih =>
    rw [isWalk_cons] at h
    have hnd' : (u :: verts G (G.head c) l).Nodup := hnd
    rw [List.nodup_cons] at hnd'
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [h.1]; intro h'; apply hnd'.1; rw [h']; simp [verts]
    · exact ih h.2 hnd'.2 a ha

end general

/-! ## The bundle gadget -/

section bundle

variable (I : CompletionInst)

/-- an original node of `D` inside `D'` -/
def gι (v : Fin I.G.n) : Fin (I.G.n + 2 * I.G.arcs.length) := Fin.castAdd _ v
/-- the node `u_j` -/
def gU (j : Fin I.G.arcs.length) : Fin (I.G.n + 2 * I.G.arcs.length) :=
  ⟨I.G.n + 2 * j.val, by have := j.isLt; omega⟩
/-- the node `v_j` -/
def gW (j : Fin I.G.arcs.length) : Fin (I.G.n + 2 * I.G.arcs.length) :=
  ⟨I.G.n + 2 * j.val + 1, by have := j.isLt; omega⟩

/-- `D'` with arcs indexed by `Fin m × Fin 5` -/
def H : Digraph (Fin (I.G.n + 2 * I.G.arcs.length)) (Fin I.G.arcs.length × Fin 5) :=
  ⟨fun x => (bundleArc I.G I.Ebar x.1 x.2).1, fun x => (bundleArc I.G I.Ebar x.1 x.2).2⟩

/-- `D` -/
abbrev D := I.G.toDigraph

variable {I}

@[simp] lemma gι_inj {v v' : Fin I.G.n} : gι I v = gι I v' ↔ v = v' := by
  simp [gι, Fin.ext_iff]
@[simp] lemma gU_inj {j j' : Fin I.G.arcs.length} : gU I j = gU I j' ↔ j = j' := by
  simp [gU, Fin.ext_iff]
@[simp] lemma gW_inj {j j' : Fin I.G.arcs.length} : gW I j = gW I j' ↔ j = j' := by
  simp [gW, Fin.ext_iff]
@[simp] lemma gι_ne_gU {v : Fin I.G.n} {j : Fin I.G.arcs.length} : gι I v ≠ gU I j := by
  simp only [gι, gU, ne_eq, Fin.ext_iff, Fin.val_castAdd]; have := v.isLt; omega
@[simp] lemma gU_ne_gι {v : Fin I.G.n} {j : Fin I.G.arcs.length} : gU I j ≠ gι I v :=
  fun h => gι_ne_gU h.symm
@[simp] lemma gι_ne_gW {v : Fin I.G.n} {j : Fin I.G.arcs.length} : gι I v ≠ gW I j := by
  simp only [gι, gW, ne_eq, Fin.ext_iff, Fin.val_castAdd]; have := v.isLt; omega
@[simp] lemma gW_ne_gι {v : Fin I.G.n} {j : Fin I.G.arcs.length} : gW I j ≠ gι I v :=
  fun h => gι_ne_gW h.symm
@[simp] lemma gU_ne_gW {j j' : Fin I.G.arcs.length} : gU I j ≠ gW I j' := by
  simp only [gU, gW, ne_eq, Fin.ext_iff]; omega
@[simp] lemma gW_ne_gU {j j' : Fin I.G.arcs.length} : gW I j ≠ gU I j' :=
  fun h => gU_ne_gW h.symm

lemma H_tail_in {j : Fin I.G.arcs.length} (hj : j ∈ I.Ebar) (r : Fin 5) :
    (H I).tail (j, r) = ![gι I ((D I).tail j), gι I ((D I).tail j), gU I j, gU I j, gW I j] r := by
  simp only [H, bundleArc, hj, if_true]
  fin_cases r <;> rfl

lemma H_head_in {j : Fin I.G.arcs.length} (hj : j ∈ I.Ebar) (r : Fin 5) :
    (H I).head (j, r) = ![gU I j, gW I j, gW I j, gι I ((D I).head j), gι I ((D I).head j)] r := by
  simp only [H, bundleArc, hj, if_true]
  fin_cases r <;> rfl

lemma H_tail_out {j : Fin I.G.arcs.length} (hj : j ∉ I.Ebar) (r : Fin 5) :
    (H I).tail (j, r) = if r = 0 then gι I ((D I).tail j) else gU I j := by
  simp only [H, bundleArc, hj, if_false]
  split_ifs <;> rfl

lemma H_head_out {j : Fin I.G.arcs.length} (hj : j ∉ I.Ebar) (r : Fin 5) :
    (H I).head (j, r) = if r = 0 then gι I ((D I).head j) else gU I j := by
  simp only [H, bundleArc, hj, if_false]
  split_ifs <;> rfl

/-- the partial inverse of `gι` -/
def ιinv (x : Fin (I.G.n + 2 * I.G.arcs.length)) : Option (Fin I.G.n) :=
  if h : x.val < I.G.n then some ⟨x.val, h⟩ else none

@[simp] lemma ιinv_gι (v : Fin I.G.n) : ιinv (gι I v) = some v := by
  simp [ιinv, gι]
@[simp] lemma ιinv_gU (j : Fin I.G.arcs.length) : ιinv (gU I j) = none := by
  simp [ιinv, gU]
@[simp] lemma ιinv_gW (j : Fin I.G.arcs.length) : ιinv (gW I j) = none := by
  have : ¬ (I.G.n + 2 * j.val + 1 < I.G.n) := by omega
  simp [ιinv, gW, this]

/-- the node of `D` that a node of `D'` hangs from -/
def orig (x : Fin (I.G.n + 2 * I.G.arcs.length)) : Fin I.G.n :=
  if h : x.val < I.G.n then ⟨x.val, h⟩
  else (D I).tail ⟨(x.val - I.G.n) / 2, by have := x.isLt; omega⟩

@[simp] lemma orig_gι (v : Fin I.G.n) : orig (gι I v) = v := by simp [orig, gι]
@[simp] lemma orig_gU (j : Fin I.G.arcs.length) : orig (gU I j) = (D I).tail j := by
  have : ¬ (gU I j).val < I.G.n := by simp [gU]
  have h2 : ((gU I j).val - I.G.n) / 2 = j.val := by simp [gU]
  simp only [orig, this, dif_neg, not_false_eq_true]
  congr 1; exact Fin.ext h2
@[simp] lemma orig_gW (j : Fin I.G.arcs.length) : orig (gW I j) = (D I).tail j := by
  have : ¬ (gW I j).val < I.G.n := by simp only [gW]; omega
  have h2 : ((gW I j).val - I.G.n) / 2 = j.val := by
    show (I.G.n + 2 * j.val + 1 - I.G.n) / 2 = j.val; omega
  simp only [orig, this, dif_neg, not_false_eq_true]
  congr 1; exact Fin.ext h2

/-- the arc of `D` emitted when the walk in `D'` re-enters an original node -/
def emit (a : Fin I.G.arcs.length × Fin 5) : Option (Fin I.G.arcs.length) :=
  if (a.1 ∈ I.Ebar ∧ (a.2 = 3 ∨ a.2 = 4)) ∨ (a.1 ∉ I.Ebar ∧ a.2 = 0) then some a.1 else none

/-- the projection of a walk of `D'` to `D` -/
def proj (l : List (Fin I.G.arcs.length × Fin 5)) : List (Fin I.G.arcs.length) := l.filterMap emit

lemma emit_head (a : Fin I.G.arcs.length × Fin 5) :
    ιinv ((H I).head a) = (emit a).map (D I).head := by
  obtain ⟨j, r⟩ := a
  by_cases hj : j ∈ I.Ebar
  · rw [H_head_in hj]; fin_cases r <;> simp [emit, hj]
  · rw [H_head_out hj]; fin_cases r <;> simp [emit, hj]

lemma emit_none (a : Fin I.G.arcs.length × Fin 5) (hloop : (H I).tail a ≠ (H I).head a)
    (he : emit a = none) : orig ((H I).head a) = orig ((H I).tail a) := by
  obtain ⟨j, r⟩ := a
  by_cases hj : j ∈ I.Ebar
  · rw [H_head_in hj, H_tail_in hj]; rw [H_head_in hj, H_tail_in hj] at hloop
    fin_cases r <;> simp_all [emit]
  · rw [H_head_out hj, H_tail_out hj]; rw [H_head_out hj, H_tail_out hj] at hloop
    fin_cases r <;> simp_all [emit]

lemma emit_some (a : Fin I.G.arcs.length × Fin 5) (j : Fin I.G.arcs.length) (he : emit a = some j) :
    (D I).tail j = orig ((H I).tail a) ∧ (D I).head j = orig ((H I).head a) := by
  obtain ⟨j', r⟩ := a
  have hj' : j' = j := by
    unfold emit at he; split_ifs at he; simpa using he
  subst hj'
  by_cases hj : j' ∈ I.Ebar
  · rw [H_head_in hj, H_tail_in hj]
    fin_cases r <;> simp_all [emit]
  · rw [H_head_out hj, H_tail_out hj]
    fin_cases r <;> simp_all [emit]

lemma mem_proj (l : List (Fin I.G.arcs.length × Fin 5)) (j : Fin I.G.arcs.length) :
    j ∈ proj l ↔ (j ∈ I.Ebar ∧ ((j, 3) ∈ l ∨ (j, 4) ∈ l)) ∨ (j ∉ I.Ebar ∧ (j, 0) ∈ l) := by
  simp only [proj, List.mem_filterMap]
  constructor
  · rintro ⟨⟨j', r⟩, hm, he⟩
    unfold emit at he
    split_ifs at he with hc
    simp only [Option.some.injEq] at he
    subst he
    rcases hc with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩
    · subst h2; exact Or.inl ⟨h1, Or.inl hm⟩
    · subst h2; exact Or.inl ⟨h1, Or.inr hm⟩
    · subst h2; exact Or.inr ⟨h1, hm⟩
  · rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2⟩)
    · exact ⟨_, h2, by simp [emit, h1]⟩
    · exact ⟨_, h2, by simp [emit, h1]⟩
    · exact ⟨_, h2, by simp [emit, h1]⟩

lemma proj_walk : ∀ (l : List (Fin I.G.arcs.length × Fin 5)) (x : Fin (I.G.n + 2 * I.G.arcs.length))
    (w : Fin I.G.n), IsWalk (H I) x (gι I w) l → (∀ a ∈ l, (H I).tail a ≠ (H I).head a) →
    IsWalk (D I) (orig x) w (proj l) := by
  intro l
  induction l with
  | nil => intro x w h _; simp only [isWalk_nil] at h; subst h; simp [proj]
  | cons a l ih =>
    intro x w h hl
    rw [isWalk_cons] at h
    have ih' := ih _ w h.2 (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    simp only [proj, List.filterMap_cons]
    cases he : emit a with
    | none =>
      rw [emit_none a (hl a (by simp)) he, h.1] at ih'; exact ih'
    | some j =>
      obtain ⟨h1, h2⟩ := emit_some a j he
      rw [isWalk_cons]
      refine ⟨by rw [h1, h.1], ?_⟩
      rw [h2]; exact ih'

lemma verts_proj (l : List (Fin I.G.arcs.length × Fin 5)) (s : Fin I.G.n) :
    verts (D I) s (proj l) = (verts (H I) (gι I s) l).filterMap ιinv := by
  simp only [verts, List.filterMap_cons, ιinv_gι, List.filterMap_map, proj]
  congr 1
  rw [List.map_filterMap]
  congr 1
  funext a
  simp [Function.comp, emit_head]

lemma proj_path {s t : Fin I.G.n} {l : List (Fin I.G.arcs.length × Fin 5)}
    (h : IsWalk (H I) (gι I s) (gι I t) l) (hnd : (verts (H I) (gι I s) l).Nodup) :
    (D I).IsPath s t (proj l).toFinset := by
  apply isPath_of_walk
  · have := proj_walk l _ t h (noLoop (H I) h hnd)
    simpa using this
  · rw [verts_proj]
    refine hnd.filterMap ?_
    intro a a' b ha ha'
    simp only [ιinv, Option.mem_def] at ha ha'
    split_ifs at ha ha'
    simp only [Option.some.injEq] at ha ha'
    have e1 := congrArg Fin.val ha
    have e2 := congrArg Fin.val ha'
    simp only at e1 e2
    exact Fin.ext (by omega)

/-- arcs of `D'` with a given tail/head -/
lemma tail_eq_U {j : Fin I.G.arcs.length} (hj : j ∈ I.Ebar) {b : Fin I.G.arcs.length × Fin 5}
    (h : (H I).tail b = gU I j) : b = (j, 2) ∨ b = (j, 3) := by
  obtain ⟨j', r⟩ := b
  by_cases hj' : j' ∈ I.Ebar
  · rw [H_tail_in hj'] at h; fin_cases r <;> simp_all
  · rw [H_tail_out hj'] at h; fin_cases r <;> simp_all

lemma head_eq_U {j : Fin I.G.arcs.length} (hj : j ∈ I.Ebar) {b : Fin I.G.arcs.length × Fin 5}
    (h : (H I).head b = gU I j) : b = (j, 0) := by
  obtain ⟨j', r⟩ := b
  by_cases hj' : j' ∈ I.Ebar
  · rw [H_head_in hj'] at h; fin_cases r <;> simp_all
  · rw [H_head_out hj'] at h; fin_cases r <;> simp_all

lemma tail_eq_W {j : Fin I.G.arcs.length} {b : Fin I.G.arcs.length × Fin 5}
    (h : (H I).tail b = gW I j) : b = (j, 4) := by
  obtain ⟨j', r⟩ := b
  by_cases hj' : j' ∈ I.Ebar
  · rw [H_tail_in hj'] at h; fin_cases r <;> simp_all
  · rw [H_tail_out hj'] at h; fin_cases r <;> simp_all

lemma head_eq_W {j : Fin I.G.arcs.length} {b : Fin I.G.arcs.length × Fin 5}
    (h : (H I).head b = gW I j) : b = (j, 1) ∨ b = (j, 2) := by
  obtain ⟨j', r⟩ := b
  by_cases hj' : j' ∈ I.Ebar
  · rw [H_head_in hj'] at h; fin_cases r <;> simp_all
  · rw [H_head_out hj'] at h; fin_cases r <;> simp_all

/-- Inside a path of `D'`, the gadget `B_j` (`j ∈ Ē`) is traversed along one of the three
`u`-`v`-routes or not at all; the route is determined by the arcs `(u, u_j)` and `(v_j, v)`. -/
lemma gadget_det {s t : Fin I.G.n} {l : List (Fin I.G.arcs.length × Fin 5)}
    (h : IsWalk (H I) (gι I s) (gι I t) l) (hnd : (verts (H I) (gι I s) l).Nodup)
    {j : Fin I.G.arcs.length} (hj : j ∈ I.Ebar) :
    ((j, 1) ∈ l ↔ (j, 0) ∉ l ∧ (j, 4) ∈ l) ∧ ((j, 2) ∈ l ↔ (j, 0) ∈ l ∧ (j, 4) ∈ l) ∧
      ((j, 3) ∈ l ↔ (j, 0) ∈ l ∧ (j, 4) ∉ l) := by
  have T := H_tail_in hj
  have Hd := H_head_in hj
  have f1 : ¬ ((j, 0) ∈ l ∧ (j, 1) ∈ l) := fun ⟨a, b⟩ => by
    have := uniq_tail (H I) h hnd a b (by rw [T, T]; rfl); simp at this
  have f2 : ¬ ((j, 3) ∈ l ∧ (j, 4) ∈ l) := fun ⟨a, b⟩ => by
    have := uniq_head (H I) hnd a b (by rw [Hd, Hd]; rfl); simp at this
  have f3 : ¬ ((j, 2) ∈ l ∧ (j, 3) ∈ l) := fun ⟨a, b⟩ => by
    have := uniq_tail (H I) h hnd a b (by rw [T, T]; rfl); simp at this
  have f4 : ¬ ((j, 1) ∈ l ∧ (j, 2) ∈ l) := fun ⟨a, b⟩ => by
    have := uniq_head (H I) hnd a b (by rw [Hd, Hd]; rfl); simp at this
  have e1 : (j, 0) ∈ l → (j, 2) ∈ l ∨ (j, 3) ∈ l := fun a => by
    obtain ⟨b, hb, hb'⟩ := succ_arc (H I) h a (by rw [Hd]; simp)
    rw [Hd] at hb'
    rcases tail_eq_U hj hb' with rfl | rfl
    · exact Or.inl hb
    · exact Or.inr hb
  have e2 : (j, 2) ∈ l → (j, 0) ∈ l := fun a => by
    obtain ⟨b, hb, hb'⟩ := pred_arc (H I) h a (by rw [T]; simp)
    rw [T] at hb'
    rw [head_eq_U hj hb'] at hb; exact hb
  have e3 : (j, 2) ∈ l → (j, 4) ∈ l := fun a => by
    obtain ⟨b, hb, hb'⟩ := succ_arc (H I) h a (by rw [Hd]; simp)
    rw [Hd] at hb'
    rw [tail_eq_W hb'] at hb; exact hb
  have e4 : (j, 1) ∈ l → (j, 4) ∈ l := fun a => by
    obtain ⟨b, hb, hb'⟩ := succ_arc (H I) h a (by rw [Hd]; simp)
    rw [Hd] at hb'
    rw [tail_eq_W hb'] at hb; exact hb
  have e5 : (j, 3) ∈ l → (j, 0) ∈ l := fun a => by
    obtain ⟨b, hb, hb'⟩ := pred_arc (H I) h a (by rw [T]; simp)
    rw [T] at hb'
    rw [head_eq_U hj hb'] at hb; exact hb
  have e6 : (j, 4) ∈ l → (j, 1) ∈ l ∨ (j, 2) ∈ l := fun a => by
    obtain ⟨b, hb, hb'⟩ := pred_arc (H I) h a (by rw [T]; simp)
    rw [T] at hb'
    rcases head_eq_W hb' with rfl | rfl
    · exact Or.inl hb
    · exact Or.inr hb
  refine ⟨⟨fun p1 => ⟨fun p0 => f1 ⟨p0, p1⟩, e4 p1⟩, fun ⟨np0, p4⟩ => ?_⟩,
    ⟨fun p2 => ⟨e2 p2, e3 p2⟩, fun ⟨p0, p4⟩ => ?_⟩,
    ⟨fun p3 => ⟨e5 p3, fun p4 => f2 ⟨p3, p4⟩⟩, fun ⟨p0, np4⟩ => ?_⟩⟩
  · rcases e6 p4 with p1 | p2
    · exact p1
    · exact absurd (e2 p2) np0
  · rcases e1 p0 with p2 | p3
    · exact p2
    · exact absurd ⟨p3, p4⟩ f2
  · rcases e1 p0 with p2 | p3
    · exact absurd (e3 p2) np4
    · exact p3

end bundle

end IC411

end

-- ===== Solutions/ICT0.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl

namespace ICT

open IC46 IC411

section loc

variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (G : Digraph V E)

/-- Local description of an `s`-`t`-path (for `s ≠ t`): unique in/out arcs, the right
behaviour at the end points, successor/predecessor closure, and a strictly increasing
potential (no cycle). -/
structure Loc (s t : V) (P : Finset E) : Prop where
  ne : s ≠ t
  ut : ∀ a ∈ P, ∀ b ∈ P, G.tail a = G.tail b → a = b
  uh : ∀ a ∈ P, ∀ b ∈ P, G.head a = G.head b → a = b
  st : ∃ a ∈ P, G.tail a = s
  nh : ∀ a ∈ P, G.head a ≠ s
  nt : ∀ a ∈ P, G.tail a ≠ t
  succ : ∀ a ∈ P, G.head a ≠ t → ∃ b ∈ P, G.tail b = G.head a
  pred : ∀ a ∈ P, G.tail a ≠ s → ∃ b ∈ P, G.head b = G.tail a
  pot : ∃ π : V → ℕ, ∀ a ∈ P, π (G.tail a) < π (G.head a)

lemma loc_of_isPath {s t : V} {P : Finset E} (hst : s ≠ t) (h : G.IsPath s t P) :
    Loc G s t P := by
  obtain ⟨l, hw, hnd, rfl⟩ := (isPath_iff G).1 h
  have hl : l ≠ [] := by
    rintro rfl; exact hst hw
  have hlen : (verts G s l).length = l.length + 1 := by simp [verts]
  refine ⟨hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    exact uniq_tail G hw hnd (List.mem_toFinset.1 ha) (List.mem_toFinset.1 hb) hab
  · intro a ha b hb hab
    exact uniq_head G hnd (List.mem_toFinset.1 ha) (List.mem_toFinset.1 hb) hab
  · cases l with
    | nil => exact absurd rfl hl
    | cons a l => exact ⟨a, by simp, hw.1⟩
  · intro a ha hs
    have h1 : (verts G s l).Nodup := hnd
    simp only [verts, List.nodup_cons] at h1
    apply h1.1
    rw [← hs]; exact List.mem_map_of_mem (List.mem_toFinset.1 ha)
  · intro a ha htl
    have h1 := walk_tails G hw
    have hlast : (verts G s l).getLast (by simp [verts]) = t := by
      have := hw.last G hl
      simp only [verts]
      rw [List.getLast_cons (by simpa using hl), List.getLast_map]
      exact this
    have hsplit := List.dropLast_append_getLast (l := verts G s l) (by simp [verts])
    have hnd2 := hnd
    rw [← hsplit, hlast, List.nodup_append] at hnd2
    have hmem : t ∈ (verts G s l).dropLast := by
      rw [← h1, ← htl]; exact List.mem_map_of_mem (List.mem_toFinset.1 ha)
    exact hnd2.2.2 t hmem t (by simp) rfl
  · intro a ha hat
    obtain ⟨b, hb, hb'⟩ := succ_arc G hw (List.mem_toFinset.1 ha) hat
    exact ⟨b, List.mem_toFinset.2 hb, hb'⟩
  · intro a ha has
    obtain ⟨b, hb, hb'⟩ := pred_arc G hw (List.mem_toFinset.1 ha) has
    exact ⟨b, List.mem_toFinset.2 hb, hb'⟩
  · refine ⟨fun v => (verts G s l).idxOf v, ?_⟩
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 ha)
    have h1 := hw.getElem_verts G i hi
    have h2 : G.head l[i] = (verts G s l)[i + 1]'(by omega) := by
      simp [verts]
    show List.idxOf _ _ < List.idxOf _ _
    rw [h1, h2, hnd.idxOf_getElem, hnd.idxOf_getElem]
    omega

/-- Following successors from a node yields a walk to `t` inside `P`. -/
lemma walk_to_t {s t : V} {P : Finset E} (h : Loc G s t P) (π : V → ℕ)
    (hπ : ∀ a ∈ P, π (G.tail a) < π (G.head a)) :
    ∀ (n : ℕ) (x : V), (P.filter (fun b => π x ≤ π (G.tail b))).card ≤ n →
      (x = s ∨ ∃ a ∈ P, G.head a = x) →
      ∃ l : List E, IsWalk G x t l ∧ (∀ b ∈ l, b ∈ P) ∧ ∀ v ∈ verts G x l, π x ≤ π v ∧
        (v ≠ x → π x < π v) := by
  intro n
  induction n with
  | zero =>
    intro x hx hxs
    by_cases hxt : x = t
    · subst hxt; exact ⟨[], rfl, by simp, by simp [verts]⟩
    · exfalso
      obtain ⟨b, hb, hbx⟩ : ∃ b ∈ P, G.tail b = x := by
        rcases hxs with rfl | ⟨a, ha, rfl⟩
        · exact h.st
        · exact h.succ a ha hxt
      have : b ∈ P.filter (fun b => π x ≤ π (G.tail b)) := by
        simp [hb, hbx]
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hx)] at this
      simp at this
  | succ n ih =>
    intro x hx hxs
    by_cases hxt : x = t
    · subst hxt; exact ⟨[], rfl, by simp, by simp [verts]⟩
    obtain ⟨b, hb, hbx⟩ : ∃ b ∈ P, G.tail b = x := by
      rcases hxs with rfl | ⟨a, ha, rfl⟩
      · exact h.st
      · exact h.succ a ha hxt
    have hlt : π x < π (G.head b) := by rw [← hbx]; exact hπ b hb
    have hsub : P.filter (fun c => π (G.head b) ≤ π (G.tail c)) ⊂
        P.filter (fun c => π x ≤ π (G.tail c)) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨b, by simp [hb, hbx], ?_⟩
        simp only [Finset.mem_filter, not_and, not_le]
        intro _; rw [hbx]; exact hlt
      · intro c; simp only [Finset.mem_filter]
        rintro ⟨hc, hc'⟩; exact ⟨hc, by omega⟩
    have hcard := Finset.card_lt_card hsub
    obtain ⟨l, hw, hlP, hlv⟩ := ih (G.head b) (by omega) (Or.inr ⟨b, hb, rfl⟩)
    refine ⟨b :: l, ⟨hbx, hw⟩, ?_, ?_⟩
    · intro c hc; rcases List.mem_cons.1 hc with rfl | hc
      · exact hb
      · exact hlP c hc
    · intro v hv
      simp only [verts, List.map_cons, List.mem_cons] at hv
      rcases hv with rfl | hv
      · simp
      · have : v ∈ verts G (G.head b) l := by
          simp only [verts, List.mem_cons]; exact hv
        have := (hlv v this).1
        constructor <;> intros <;> omega

lemma isPath_of_loc {s t : V} {P : Finset E} (h : Loc G s t P) : G.IsPath s t P := by
  obtain ⟨π, hπ⟩ := h.pot
  obtain ⟨l, hw, hlP, hlv⟩ := walk_to_t G h π hπ _ s le_rfl (Or.inl rfl)
  have hnd : (verts G s l).Nodup := by
    -- strictly increasing potential along the walk
    have key : ∀ (x : V) (l : List E), IsWalk G x t l → (∀ b ∈ l, b ∈ P) →
        (verts G x l).Nodup := by
      intro x l
      induction l generalizing x with
      | nil => intro _ _; simp [verts]
      | cons b l ih =>
        intro hw hP
        rw [isWalk_cons] at hw
        have ih' := ih (G.head b) hw.2 (fun c hc => hP c (List.mem_cons_of_mem _ hc))
        have hge : ∀ v ∈ verts G (G.head b) l, π (G.head b) ≤ π v := by
          -- potential increases along the walk inside `P`
          have aux : ∀ (y : V) (l : List E), IsWalk G y t l → (∀ c ∈ l, c ∈ P) →
              ∀ v ∈ verts G y l, π y ≤ π v := by
            intro y l
            induction l generalizing y with
            | nil => intro _ _ v hv; simp [verts] at hv; rw [hv]
            | cons c l ih2 =>
              intro hw2 hP2 v hv
              rw [isWalk_cons] at hw2
              simp only [verts, List.map_cons, List.mem_cons] at hv
              rcases hv with rfl | hv
              · exact le_rfl
              · have h1 := ih2 (G.head c) hw2.2 (fun d hd => hP2 d (List.mem_cons_of_mem _ hd)) v
                  (by simp only [verts, List.mem_cons]; exact hv)
                have h2 := hπ c (hP2 c (by simp))
                rw [hw2.1] at h2
                omega
          exact aux _ l hw.2 (fun c hc => hP c (List.mem_cons_of_mem _ hc))
        have hlt : π x < π (G.head b) := by rw [← hw.1]; exact hπ b (hP b (by simp))
        show (x :: verts G (G.head b) l).Nodup
        rw [List.nodup_cons]
        refine ⟨fun hx => ?_, ih'⟩
        have := hge x hx; omega
    exact key s l hw hlP
  have hPl : P = l.toFinset := by
    apply le_antisymm
    · by_contra hne
      have hex : (P.filter (fun a => a ∉ l)).Nonempty := by
        rw [Finset.not_subset] at hne
        obtain ⟨a, ha, hal⟩ := hne
        exact ⟨a, by simp [ha, List.mem_toFinset.not.1 hal]⟩
      obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image _ (fun a => π (G.tail a)) hex
      simp only [Finset.mem_filter] at ha hmin
      by_cases has : G.tail a = s
      · obtain ⟨c, l', rfl⟩ : ∃ c l', l = c :: l' := by
          cases l with
          | nil => exact absurd hw h.ne
          | cons c l' => exact ⟨c, l', rfl⟩
        have hc := hw.1
        have : a = c := h.ut a ha.1 c (hlP c (by simp)) (by rw [has, hc])
        exact ha.2 (by rw [this]; simp)
      · obtain ⟨b, hb, hbh⟩ := h.pred a ha.1 has
        have hbl : b ∈ l := by
          by_contra hbl
          have := hmin b ⟨hb, hbl⟩
          have h2 := hπ b hb
          rw [hbh] at h2; omega
        have hbt : G.head b ≠ t := by rw [hbh]; exact h.nt a ha.1
        obtain ⟨c, hc, hct⟩ := succ_arc G hw hbl hbt
        have : c = a := h.ut c (hlP c hc) a ha.1 (by rw [hct, hbh])
        exact ha.2 (this ▸ hc)
    · intro c hc; exact hlP c (List.mem_toFinset.1 hc)
  rw [hPl]
  exact isPath_of_walk G hw hnd

theorem isPath_iff_loc {s t : V} {P : Finset E} (hst : s ≠ t) :
    G.IsPath s t P ↔ Loc G s t P :=
  ⟨loc_of_isPath G hst, isPath_of_loc G⟩

/-- Two `s`-`t`-paths, one inside the other, are equal. -/
lemma loc_sub_eq {s t : V} {P Q : Finset E} (hQ : Loc G s t Q) (hP : Loc G s t P)
    (hsub : Q ⊆ P) : Q = P := by
  apply le_antisymm hsub
  obtain ⟨π, hπ⟩ := hP.pot
  by_contra hne
  have hex : (P.filter (fun a => a ∉ Q)).Nonempty := by
    rw [Finset.not_subset] at hne
    obtain ⟨a, ha, haQ⟩ := hne
    exact ⟨a, by simp [ha, haQ]⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image _ (fun a => π (G.tail a)) hex
  simp only [Finset.mem_filter] at ha hmin
  by_cases has : G.tail a = s
  · obtain ⟨c, hc, hcs⟩ := hQ.st
    have : c = a := hP.ut c (hsub hc) a ha.1 (by rw [hcs, has])
    exact ha.2 (this ▸ hc)
  · obtain ⟨b, hb, hbh⟩ := hP.pred a ha.1 has
    have hbQ : b ∈ Q := by
      by_contra hbQ
      have := hmin b ⟨hb, hbQ⟩
      have h2 := hπ b hb
      rw [hbh] at h2; omega
    have hbt : G.head b ≠ t := by rw [hbh]; exact hP.nt a ha.1
    obtain ⟨c, hc, hct⟩ := hQ.succ b hbQ hbt
    have : c = a := hP.ut c (hsub hc) a ha.1 (by rw [hct, hbh])
    exact ha.2 (this ▸ hc)

lemma path_sub_eq {s t : V} {P Q : Finset E} (hst : s ≠ t) (hQ : G.IsPath s t Q)
    (hP : G.IsPath s t P) (hsub : Q ⊆ P) : Q = P :=
  loc_sub_eq G (loc_of_isPath G hst hQ) (loc_of_isPath G hst hP) hsub


lemma Loc.en {s t : V} {P : Finset E} (h : Loc G s t P) : ∃ a ∈ P, G.head a = t := by
  obtain ⟨π, hπ⟩ := h.pot
  obtain ⟨e0, he0, _⟩ := h.st
  obtain ⟨e, he, hmax⟩ := Finset.exists_max_image P (fun e => π (G.head e)) ⟨e0, he0⟩
  refine ⟨e, he, ?_⟩
  by_contra hne
  obtain ⟨f, hf, hft⟩ := h.succ e he hne
  have h1 := hmax f hf
  have h2 := hπ f hf
  rw [hft] at h2; omega

/-- A successor-closed subset of a path starting at `s` is the whole path. -/
lemma eq_of_closed {s t : V} {P N : Finset E} (hP : Loc G s t P) (hNP : N ⊆ P)
    (hst : ∃ x ∈ N, G.tail x = s) (hsucc : ∀ x ∈ N, G.head x ≠ t → ∃ y ∈ N, G.tail y = G.head x) :
    N = P := by
  apply le_antisymm hNP
  obtain ⟨π, hπ⟩ := hP.pot
  by_contra hne
  have hex : (P.filter (fun a => a ∉ N)).Nonempty := by
    rw [Finset.not_subset] at hne
    obtain ⟨a, ha, haN⟩ := hne
    exact ⟨a, by simp [ha, haN]⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image _ (fun a => π (G.tail a)) hex
  simp only [Finset.mem_filter] at ha hmin
  by_cases has : G.tail a = s
  · obtain ⟨c, hc, hcs⟩ := hst
    have : c = a := hP.ut c (hNP hc) a ha.1 (by rw [hcs, has])
    exact ha.2 (this ▸ hc)
  · obtain ⟨b, hb, hbh⟩ := hP.pred a ha.1 has
    have hbN : b ∈ N := by
      by_contra hbN
      have := hmin b ⟨hb, hbN⟩
      have h2 := hπ b hb
      rw [hbh] at h2; omega
    have hbt : G.head b ≠ t := by rw [hbh]; exact hP.nt a ha.1
    obtain ⟨c, hc, hct⟩ := hsucc b hbN hbt
    have : c = a := hP.ut c (hNP hc) a ha.1 (by rw [hct, hbh])
    exact ha.2 (this ▸ hc)

/-- A digraph with a strictly increasing potential is a DAG. -/
lemma isDAG_of_pot (π : V → ℕ) (hπ : ∀ a, π (G.tail a) < π (G.head a)) : G.IsDAG := by
  rintro C ⟨m, v, a, _, ha, _⟩
  have key : ∀ k : ℕ, (hk : k ≤ m) → π (v 0) + k ≤ π (v ⟨k, by omega⟩) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hπ (a ⟨k, by omega⟩)
      rw [(ha ⟨k, by omega⟩).1, (ha ⟨k, by omega⟩).2] at h2
      have : (⟨k, by omega⟩ : Fin (m + 1)) + 1 = ⟨k + 1, by omega⟩ := by
        ext; simp [Fin.val_add]; omega
      rw [this] at h2
      omega
  have h1 := key m le_rfl
  have h2 := hπ (a (Fin.last m))
  rw [(ha _).1, (ha _).2] at h2
  have : Fin.last m + 1 = 0 := by ext; simp [Fin.val_add]
  rw [this] at h2
  have : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := rfl
  rw [this] at h1
  omega

end loc

section iso

variable {V₁ E₁ V₂ E₂ : Type} [DecidableEq E₁] [DecidableEq E₂]
  (G₁ : Digraph V₁ E₁) (G₂ : Digraph V₂ E₂) (φ : V₁ ≃ V₂) (ψ : E₁ ≃ E₂)
  (ht : ∀ x, G₂.tail (ψ x) = φ (G₁.tail x)) (hh : ∀ x, G₂.head (ψ x) = φ (G₁.head x))
include ht hh

lemma isPath_iso {u w : V₁} {P : Finset E₁} :
    G₂.IsPath (φ u) (φ w) (P.map ψ.toEmbedding) ↔ G₁.IsPath u w P := by
  constructor
  · rintro ⟨m, v, a, hinj, hv0, hvl, ha, hP⟩
    refine ⟨m, fun i => φ.symm (v i), fun i => ψ.symm (a i), ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij; exact hinj (φ.symm.injective hij)
    · simp [hv0]
    · simp [hvl]
    · intro i
      have h1 := ht (ψ.symm (a i)); have h2 := hh (ψ.symm (a i))
      simp only [Equiv.apply_symm_apply] at h1 h2
      refine ⟨?_, ?_⟩
      · apply φ.injective; rw [← h1, (ha i).1]; simp
      · apply φ.injective; rw [← h2, (ha i).2]; simp
    · ext e
      have := congrArg (fun F => ψ e ∈ F) hP
      simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_image,
        Finset.mem_univ, true_and, eq_iff_iff] at this
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rw [this]
      constructor
      · rintro ⟨i, hi⟩; exact ⟨i, by rw [hi]; simp⟩
      · rintro ⟨i, hi⟩; exact ⟨i, by rw [← hi]; simp⟩
  · rintro ⟨m, v, a, hinj, hv0, hvl, ha, rfl⟩
    refine ⟨m, fun i => φ (v i), fun i => ψ (a i), ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij; exact hinj (φ.injective hij)
    · simp [hv0]
    · simp [hvl]
    · intro i; rw [ht, hh]; exact ⟨by rw [(ha i).1], by rw [(ha i).2]⟩
    · ext e; simp [Finset.mem_map_equiv]
      constructor
      · rintro ⟨i, hi⟩; exact ⟨i, by rw [hi]; simp⟩
      · rintro ⟨i, hi⟩; exact ⟨i, by rw [← hi]; simp⟩

lemma isPath_iso' {u w : V₁} {P : Finset E₂} :
    G₂.IsPath (φ u) (φ w) P ↔ G₁.IsPath u w (P.map ψ.symm.toEmbedding) := by
  rw [← isPath_iso G₁ G₂ φ ψ ht hh]
  congr!
  ext e; simp [Finset.mem_map_equiv]

lemma ident_iso (s t : V₁) (S : Finset E₁) :
    Ident G₂ (φ s) (φ t) (S.map ψ.toEmbedding) ↔ Ident G₁ s t S := by
  constructor
  · intro h P Q hP hQ hne
    obtain ⟨e₂, he₂, hx⟩ := h (P.map ψ.toEmbedding) (Q.map ψ.toEmbedding)
      ((isPath_iso G₁ G₂ φ ψ ht hh).2 hP) ((isPath_iso G₁ G₂ φ ψ ht hh).2 hQ)
      (fun h' => hne (Finset.map_injective _ h'))
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 he₂
    refine ⟨e, he, ?_⟩
    simpa [Finset.mem_map_equiv] using hx
  · intro h P₂ Q₂ hP hQ hne
    rw [isPath_iso' G₁ G₂ φ ψ ht hh] at hP hQ
    obtain ⟨e, he, hx⟩ := h _ _ hP hQ (fun h' => hne (by
      have := congrArg (fun F => F.map ψ.toEmbedding) h'
      simpa [Finset.map_map] using this))
    refine ⟨ψ e, Finset.mem_map_of_mem _ he, ?_⟩
    simpa [Finset.mem_map_equiv] using hx

end iso

end ICT

end

-- ===== Solutions/ICC4a.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl IdentifyControl.SwitchGadget

/-! # The switch-gadget construction of Theorem C.4: basic facts -/

namespace IC4

/-- The gadget arcs used in configuration `false` (arc `e_j` free) resp. `true` (`e'_j` free). -/
def Ga.cfg : Bool → Ga → Bool
  | false, .sU3 => true | false, .u3U1' => true | false, .u1'T => true
  | false, .s'U2' => true | false, .u2'U3' => true | false, .u3'T' => true
  | true, .sU3' => true | true, .u3'U1 => true | true, .u1T => true
  | true, .s'U2 => true | true, .u2U3 => true | true, .u3T' => true
  | _, _ => false

lemma cfg_tl_inj : ∀ (b : Bool) (q q' : Ga), Ga.cfg b q = true → Ga.cfg b q' = true →
    q.tl = q'.tl → q = q' := by decide
lemma cfg_hd_inj : ∀ (b : Bool) (q q' : Ga), Ga.cfg b q = true → Ga.cfg b q' = true →
    q.hd = q'.hd → q = q' := by decide
lemma cfg_tl_u1 : ∀ (b : Bool) (q : Ga), Ga.cfg b q = true → q.tl ≠ u1r b := by decide
lemma cfg_tl_u2 : ∀ (b : Bool) (q : Ga), Ga.cfg b q = true → q.tl ≠ u2r b := by decide
lemma cfg_hd_u1 : ∀ (b : Bool) (q : Ga), Ga.cfg b q = true → q.hd ≠ u1r b := by decide
lemma cfg_hd_u2 : ∀ (b : Bool) (q : Ga), Ga.cfg b q = true → q.hd ≠ u2r b := by decide
lemma tl_ne_T : ∀ q : Ga, q.tl ≠ .T := by decide
lemma tl_ne_T' : ∀ q : Ga, q.tl ≠ .T' := by decide
lemma hd_ne_S : ∀ q : Ga, q.hd ≠ .S := by decide
lemma hd_ne_S' : ∀ q : Ga, q.hd ≠ .S' := by decide
lemma cfg_succ : ∀ (b : Bool) (q : Ga), Ga.cfg b q = true → q.hd ≠ .T → q.hd ≠ .T' →
    ∃ q', Ga.cfg b q' = true ∧ q'.tl = q.hd := by decide
lemma cfg_pred : ∀ (b : Bool) (q : Ga), Ga.cfg b q = true → q.tl ≠ .S → q.tl ≠ .S' →
    ∃ q', Ga.cfg b q' = true ∧ q'.hd = q.tl := by decide
lemma u1r_inj : ∀ p p' : Bool, u1r p = u1r p' → p = p' := by decide
lemma u2r_inj : ∀ p p' : Bool, u2r p = u2r p' → p = p' := by decide
lemma u1r_ne_u2r : ∀ p p' : Bool, u1r p ≠ u2r p' := by decide

section construction

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (D : Digraph V E) (s t : V) {r : ℕ} (a b : Fin r → E)

open N4 A4

/-- Arcs of the proper path built from configurations `c` and a path `R` of `D`. -/
def inPS (c : Fin r → Bool) (R : Finset E) : A4 E r → Prop
  | .old e => e ∈ R ∧ pairedB a b e = false
  | .gd j q => Ga.cfg (c j) q = true
  | .sb0 j p => pa a b j p ∈ R
  | .sb1 j p => pa a b j p ∈ R
  | .sb2 j p => pa a b j p ∈ R
  | .fc _ => True
  | .bc _ => True

instance (c : Fin r → Bool) (R : Finset E) : DecidablePred (inPS a b c R) := by
  intro x; cases x <;> simp only [inPS] <;> infer_instance

def PS (c : Fin r → Bool) (R : Finset E) : Finset (A4 E r) := Finset.univ.filter (inPS a b c R)

/-! ## Basic facts -/

@[simp] lemma fwdOut_zero : fwdOut (V := V) (0 : Fin (r + 1)) = src := by simp [fwdOut]
@[simp] lemma fwdOut_succ (j : Fin r) : fwdOut (V := V) j.succ = g j .T := by
  simp [fwdOut]
@[simp] lemma fwdIn_last : fwdIn s (Fin.last r) = o s := by simp [fwdIn]
@[simp] lemma fwdIn_castSucc (j : Fin r) : fwdIn s j.castSucc = g j .S := by simp [fwdIn]
@[simp] lemma bwdOut_last : bwdOut t (Fin.last r) = o t := by simp [bwdOut]
@[simp] lemma bwdOut_castSucc (j : Fin r) : bwdOut t j.castSucc = g j .T' := by simp [bwdOut]
@[simp] lemma bwdIn_zero : bwdIn (V := V) (0 : Fin (r + 1)) = snk := by simp [bwdIn]
@[simp] lemma bwdIn_succ (j : Fin r) : bwdIn (V := V) j.succ = g j .S' := by simp [bwdIn]

lemma pa_false (j : Fin r) : pa a b j false = a j := rfl
lemma pa_true (j : Fin r) : pa a b j true = b j := rfl

lemma pairedB_pa (j : Fin r) (p : Bool) : pairedB a b (pa a b j p) = true := by
  cases p <;> simp [pairedB, pa] <;> exact ⟨j, by simp⟩

lemma pairedB_iff (e : E) : pairedB a b e = true ↔ ∃ j p, pa a b j p = e := by
  simp only [pairedB, decide_eq_true_eq]
  constructor
  · rintro ⟨j, h | h⟩
    · exact ⟨j, false, h⟩
    · exact ⟨j, true, h⟩
  · rintro ⟨j, p, rfl⟩; cases p
    · exact ⟨j, Or.inl rfl⟩
    · exact ⟨j, Or.inr rfl⟩

lemma mem_PS {c : Fin r → Bool} {R : Finset E} {x : A4 E r} : x ∈ PS a b c R ↔ inPS a b c R x := by
  simp [PS]

/-- Inversion: arcs with a given tail. -/
lemma tl_eq_o {x : A4 E r} {v : V} : tl4 D t a b x = o v ↔
    (∃ e, x = .old e ∧ D.tail e = v) ∨ (∃ j p, x = .sb0 j p ∧ D.tail (pa a b j p) = v) ∨
      (x = .bc (Fin.last r) ∧ v = t) := by
  cases x with
  | old e => simp [tl4]
  | gd j q => simp [tl4]
  | sb0 j p =>
    simp only [tl4, N4.o.injEq]
    constructor
    · intro h; exact Or.inr (Or.inl ⟨j, p, rfl, h⟩)
    · rintro (⟨e, he, _⟩ | ⟨j', p', he, h⟩ | ⟨he, _⟩)
      · cases he
      · cases he; exact h
      · cases he
  | sb1 j p => simp [tl4]
  | sb2 j p => simp [tl4]
  | fc i =>
    simp only [tl4]
    induction i using Fin.cases <;> simp
  | bc i =>
    simp only [tl4]
    induction i using Fin.lastCases with
    | last => simp [eq_comm]
    | cast j => simp [Fin.castSucc_ne_last]

lemma tl_eq_g {x : A4 E r} {j : Fin r} {q : Rl} : tl4 D t a b x = g j q ↔
    (∃ q', x = .gd j q' ∧ q'.tl = q) ∨ (∃ p, x = .sb1 j p ∧ u1r p = q) ∨
      (∃ p, x = .sb2 j p ∧ u2r p = q) ∨ (x = .fc j.succ ∧ q = .T) ∨
        (x = .bc j.castSucc ∧ q = .T') := by
  cases x with
  | old e => simp [tl4]
  | gd j' q' => simp only [tl4, N4.g.injEq]; constructor <;> aesop
  | sb0 j' p => simp [tl4]
  | sb1 j' p => simp only [tl4, N4.g.injEq]; constructor <;> aesop
  | sb2 j' p => simp only [tl4, N4.g.injEq]; constructor <;> aesop
  | fc i =>
    simp only [tl4]
    induction i using Fin.cases with
    | zero =>
      simp only [fwdOut_zero, reduceCtorEq, false_iff]
      rintro (⟨q', h, _⟩ | ⟨p, h, _⟩ | ⟨p, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> cases h
    | succ i => simp only [fwdOut_succ, N4.g.injEq]; constructor <;> aesop
  | bc i =>
    simp only [tl4]
    induction i using Fin.lastCases with
    | last => simp [Fin.castSucc_ne_last, eq_comm]
    | cast i => simp only [bwdOut_castSucc, N4.g.injEq]; constructor <;> aesop

lemma tl_eq_src {x : A4 E r} : tl4 D t a b x = src ↔ x = .fc 0 := by
  cases x with
  | fc i =>
    simp only [tl4]
    induction i using Fin.cases with
    | zero => simp
    | succ i => simp [Fin.succ_ne_zero]
  | bc i =>
    simp only [tl4]
    induction i using Fin.lastCases <;> simp
  | _ => simp [tl4]

lemma tl_ne_snk (x : A4 E r) : tl4 D t a b x ≠ snk := by
  cases x with
  | fc i => simp only [tl4]; induction i using Fin.cases <;> simp
  | bc i => simp only [tl4]; induction i using Fin.lastCases <;> simp
  | _ => simp [tl4]

lemma hd_eq_o {x : A4 E r} {v : V} : hd4 D s a b x = o v ↔
    (∃ e, x = .old e ∧ pairedB a b e = false ∧ D.head e = v) ∨
      (∃ e, x = .old e ∧ pairedB a b e = true ∧ D.tail e = v) ∨
      (∃ j p, x = .sb2 j p ∧ D.head (pa a b j p) = v) ∨ (x = .fc (Fin.last r) ∧ v = s) := by
  cases x with
  | old e =>
    simp only [hd4]
    cases h : pairedB a b e <;> simp [h]
  | gd j q => simp [hd4]
  | sb0 j p => simp [hd4]
  | sb1 j p => simp [hd4]
  | sb2 j p =>
    simp only [hd4, N4.o.injEq]
    constructor
    · intro h; exact Or.inr (Or.inr (Or.inl ⟨j, p, rfl, h⟩))
    · rintro (⟨e, he, _⟩ | ⟨e, he, _⟩ | ⟨j', p', he, h⟩ | ⟨he, _⟩)
      · cases he
      · cases he
      · cases he; exact h
      · cases he
  | fc i =>
    simp only [hd4]
    induction i using Fin.lastCases with
    | last =>
      simp only [fwdIn_last, N4.o.injEq]
      constructor
      · rintro rfl; exact Or.inr (Or.inr (Or.inr ⟨trivial, rfl⟩))
      · rintro (⟨e, h, _⟩ | ⟨e, h, _⟩ | ⟨j, p, h, _⟩ | ⟨_, rfl⟩) <;> first | cases h | rfl
    | cast j => simp [Fin.castSucc_ne_last]
  | bc i =>
    simp only [hd4]
    induction i using Fin.cases <;> simp

lemma hd_eq_g {x : A4 E r} {j : Fin r} {q : Rl} : hd4 D s a b x = g j q ↔
    (∃ q', x = .gd j q' ∧ q'.hd = q) ∨ (∃ p, x = .sb0 j p ∧ u1r p = q) ∨
      (∃ p, x = .sb1 j p ∧ u2r p = q) ∨ (x = .fc j.castSucc ∧ q = .S) ∨
        (x = .bc j.succ ∧ q = .S') := by
  cases x with
  | old e =>
    simp only [hd4]
    cases h : pairedB a b e <;> simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff] <;>
      rintro (⟨q', h, _⟩ | ⟨p, h, _⟩ | ⟨p, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> cases h
  | gd j' q' => simp only [hd4, N4.g.injEq]; constructor <;> aesop
  | sb0 j' p => simp only [hd4, N4.g.injEq]; constructor <;> aesop
  | sb1 j' p => simp only [hd4, N4.g.injEq]; constructor <;> aesop
  | sb2 j' p => simp [hd4]
  | fc i =>
    simp only [hd4]
    induction i using Fin.lastCases with
    | last =>
      simp only [fwdIn_last, reduceCtorEq, false_iff]
      rintro (⟨q', h, _⟩ | ⟨p, h, _⟩ | ⟨p, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;>
        simp only [A4.fc.injEq, A4.bc.injEq, reduceCtorEq] at h
      exact absurd h.symm (Fin.castSucc_ne_last _)
    | cast i => simp only [fwdIn_castSucc, N4.g.injEq]; constructor <;> aesop
  | bc i =>
    simp only [hd4]
    induction i using Fin.cases with
    | zero =>
      simp only [bwdIn_zero, reduceCtorEq, false_iff]
      rintro (⟨q', h, _⟩ | ⟨p, h, _⟩ | ⟨p, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> cases h
    | succ i => simp only [bwdIn_succ, N4.g.injEq]; constructor <;> aesop

lemma hd_eq_snk {x : A4 E r} : hd4 D s a b x = snk ↔ x = .bc 0 := by
  cases x with
  | fc i => simp only [hd4]; induction i using Fin.lastCases <;> simp
  | bc i =>
    simp only [hd4]
    induction i using Fin.cases with
    | zero => simp
    | succ i => simp [Fin.succ_ne_zero]
  | old e => simp only [hd4]; split_ifs <;> simp
  | _ => simp [hd4]

lemma hd_ne_src (x : A4 E r) : hd4 D s a b x ≠ src := by
  cases x with
  | fc i => simp only [hd4]; induction i using Fin.lastCases <;> simp
  | bc i => simp only [hd4]; induction i using Fin.cases <;> simp
  | old e => simp only [hd4]; split_ifs <;> simp
  | _ => simp [hd4]

end construction

end IC4

end

-- ===== Solutions/ICC4b.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl IdentifyControl.SwitchGadget

/-! # Theorem C.4: proper paths are paths (Lemma C.7) -/

namespace IC4

section proper

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (D : Digraph V E) (s t : V) {r : ℕ} (a b : Fin r → E)

open N4 A4

/-- the pair index of a paired arc -/
noncomputable def dec (e : E) : Option (Fin r × Bool) :=
  (Finset.univ.filter (fun jp : Fin r × Bool => pa a b jp.1 jp.2 = e)).toList.head?

lemma dec_spec {e : E} {j : Fin r} {p : Bool} (h : dec a b e = some (j, p)) : pa a b j p = e := by
  unfold dec at h
  have := List.mem_of_mem_head? h
  simpa using this

lemma dec_none {e : E} (h : dec a b e = none) : pairedB a b e = false := by
  unfold dec at h
  rw [List.head?_eq_none_iff, Finset.toList_eq_nil, Finset.filter_eq_empty_iff] at h
  cases hp : pairedB a b e
  · rfl
  · obtain ⟨j, p, hjp⟩ := (pairedB_iff a b e).1 hp
    exact absurd hjp (h (Finset.mem_univ (j, p)))

variable (hinj : ∀ j p j' p', pa a b j p = pa a b j' p' → j = j' ∧ p = p')
include hinj

lemma dec_pa (j : Fin r) (p : Bool) : dec a b (pa a b j p) = some (j, p) := by
  unfold dec
  have : Finset.univ.filter (fun jp : Fin r × Bool => pa a b jp.1 jp.2 = pa a b j p) = {(j, p)} := by
    ext ⟨j', p'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h; exact hinj _ _ _ _ h
    · rintro ⟨rfl, rfl⟩; rfl
  rw [this, Finset.toList_singleton]; rfl

omit hinj

noncomputable def lift0 (e : E) : A4 E r :=
  match dec a b e with | some (j, p) => .sb0 j p | none => .old e
noncomputable def lift2 (e : E) : A4 E r :=
  match dec a b e with | some (j, p) => .sb2 j p | none => .old e

variable (R : Finset E)

noncomputable def nxtR (v : V) : Option E := (R.filter (fun e => D.tail e = v)).toList.head?
noncomputable def prvR (v : V) : Option E := (R.filter (fun e => D.head e = v)).toList.head?

lemma nxtR_spec {v : V} {e : E} (h : nxtR D R v = some e) : e ∈ R ∧ D.tail e = v := by
  unfold nxtR at h; simpa using List.mem_of_mem_head? h
lemma prvR_spec {v : V} {e : E} (h : prvR D R v = some e) : e ∈ R ∧ D.head e = v := by
  unfold prvR at h; simpa using List.mem_of_mem_head? h

lemma nxtR_eq (hut : ∀ x ∈ R, ∀ y ∈ R, D.tail x = D.tail y → x = y) {e : E} (he : e ∈ R) :
    nxtR D R (D.tail e) = some e := by
  unfold nxtR
  have : R.filter (fun x => D.tail x = D.tail e) = {e} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, h⟩; exact hut x hx e he h
    · rintro rfl; exact ⟨he, rfl⟩
  rw [this, Finset.toList_singleton]; rfl
lemma prvR_eq (huh : ∀ x ∈ R, ∀ y ∈ R, D.head x = D.head y → x = y) {e : E} (he : e ∈ R) :
    prvR D R (D.head e) = some e := by
  unfold prvR
  have : R.filter (fun x => D.head x = D.head e) = {e} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, h⟩; exact huh x hx e he h
    · rintro rfl; exact ⟨he, rfl⟩
  rw [this, Finset.toList_singleton]; rfl

def nxtG (j : Fin r) : Rl → Bool → A4 E r
  | .S, false => .gd j .sU3 | .S, true => .gd j .sU3'
  | .T, _ => .fc j.succ
  | .U1, false => .sb1 j false | .U1, true => .gd j .u1T
  | .U2, false => .sb2 j false | .U2, true => .gd j .u2U3
  | .U3, false => .gd j .u3U1' | .U3, true => .gd j .u3T'
  | .S', false => .gd j .s'U2' | .S', true => .gd j .s'U2
  | .T', _ => .bc j.castSucc
  | .U1', false => .gd j .u1'T | .U1', true => .sb1 j true
  | .U2', false => .gd j .u2'U3' | .U2', true => .sb2 j true
  | .U3', false => .gd j .u3'T' | .U3', true => .gd j .u3'U1

def prvG (j : Fin r) : Rl → Bool → A4 E r
  | .S, _ => .fc j.castSucc
  | .T, false => .gd j .u1'T | .T, true => .gd j .u1T
  | .U1, false => .sb0 j false | .U1, true => .gd j .u3'U1
  | .U1', false => .gd j .u3U1' | .U1', true => .sb0 j true
  | .U2, false => .sb1 j false | .U2, true => .gd j .s'U2
  | .U2', false => .gd j .s'U2' | .U2', true => .sb1 j true
  | .U3, false => .gd j .sU3 | .U3, true => .gd j .u2U3
  | .U3', false => .gd j .u2'U3' | .U3', true => .gd j .sU3'
  | .S', _ => .bc j.succ
  | .T', false => .gd j .u3'T' | .T', true => .gd j .u3T'

variable (c : Fin r → Bool)

noncomputable def nxt : N4 V r → Option (A4 E r)
  | .o v => if v = t then some (.bc (Fin.last r)) else (nxtR D R v).map (lift0 a b)
  | .src => some (.fc 0)
  | .snk => none
  | .g j q => some (nxtG j q (c j))

noncomputable def prv : N4 V r → Option (A4 E r)
  | .o v => if v = s then some (.fc (Fin.last r)) else (prvR D R v).map (lift2 a b)
  | .src => none
  | .snk => some (.bc 0)
  | .g j q => some (prvG j q (c j))

lemma tl_nxtG (j : Fin r) (q : Rl) (p : Bool) : tl4 D t a b (nxtG j q p) = g j q := by
  cases q <;> cases p <;> simp [nxtG, tl4, Ga.tl, u1r, u2r]
lemma hd_prvG (j : Fin r) (q : Rl) (p : Bool) : hd4 D s a b (prvG j q p) = g j q := by
  cases q <;> cases p <;> simp [prvG, hd4, Ga.hd, u1r, u2r]

lemma tl_nxt {z : N4 V r} {y : A4 E r} (h : nxt D t a b R c z = some y) : tl4 D t a b y = z := by
  cases z with
  | o v =>
    simp only [nxt] at h
    split_ifs at h with hv
    · cases h; simp [tl4, hv]
    · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
      have := (nxtR_spec D R he).2
      unfold lift0
      cases hd : dec a b e with
      | none => simp [tl4, this]
      | some jp =>
        obtain ⟨j, p⟩ := jp
        simp [tl4, dec_spec a b hd, this]
  | src => simp only [nxt, Option.some.injEq] at h; subst h; simp [tl4]
  | snk => simp [nxt] at h
  | g j q => simp only [nxt, Option.some.injEq] at h; subst h; exact tl_nxtG D t a b j q (c j)

lemma hd_prv {z : N4 V r} {y : A4 E r} (h : prv D s a b R c z = some y) : hd4 D s a b y = z := by
  cases z with
  | o v =>
    simp only [prv] at h
    split_ifs at h with hv
    · cases h; simp [hd4, hv]
    · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
      have := (prvR_spec D R he).2
      unfold lift2
      cases hd : dec a b e with
      | none => simp [hd4, this, dec_none a b hd]
      | some jp =>
        obtain ⟨j, p⟩ := jp
        simp [hd4, dec_spec a b hd, this]
  | src => simp [prv] at h
  | snk => simp only [prv, Option.some.injEq] at h; subst h; simp [hd4]
  | g j q => simp only [prv, Option.some.injEq] at h; subst h; exact hd_prvG D s a b j q (c j)

variable (hR : ICT.Loc D s t R) (hc : ∀ j p, pa a b j p ∈ R → c j = p)
include hinj hR hc

lemma nxt_tl {x : A4 E r} (hx : x ∈ PS a b c R) : nxt D t a b R c (tl4 D t a b x) = some x := by
  rw [mem_PS] at hx
  cases x with
  | old e =>
    obtain ⟨he, hp⟩ := hx
    simp only [tl4, nxt, hR.nt e he, if_false, nxtR_eq D R hR.ut he, Option.map_some, lift0]
    cases hd : dec a b e with
    | none => rfl
    | some jp =>
      obtain ⟨j, p⟩ := jp
      have := pairedB_pa a b j p
      rw [dec_spec a b hd, hp] at this; cases this
  | gd j q =>
    simp only [inPS] at hx
    simp only [tl4, nxt, Option.some.injEq]
    cases hcj : c j <;> rw [hcj] at hx <;> cases q <;> simp_all [Ga.cfg, Ga.tl, nxtG]
  | sb0 j p =>
    simp only [inPS] at hx
    simp only [tl4, nxt, hR.nt _ hx, if_false, nxtR_eq D R hR.ut hx, Option.map_some, lift0,
      dec_pa a b hinj]
  | sb1 j p =>
    simp only [inPS] at hx
    have := hc j p hx
    simp only [tl4, nxt, Option.some.injEq, this]
    cases p <;> rfl
  | sb2 j p =>
    simp only [inPS] at hx
    have := hc j p hx
    simp only [tl4, nxt, Option.some.injEq, this]
    cases p <;> rfl
  | fc i =>
    simp only [tl4]
    induction i using Fin.cases with
    | zero => simp [nxt]
    | succ j => simp [nxt, nxtG]
  | bc i =>
    simp only [tl4]
    induction i using Fin.lastCases with
    | last => simp [nxt]
    | cast j => simp [nxt, nxtG]

lemma prv_hd {x : A4 E r} (hx : x ∈ PS a b c R) : prv D s a b R c (hd4 D s a b x) = some x := by
  rw [mem_PS] at hx
  cases x with
  | old e =>
    obtain ⟨he, hp⟩ := hx
    simp only [hd4, hp, Bool.false_eq_true, if_false, prv, hR.nh e he, prvR_eq D R hR.uh he,
      Option.map_some, lift2]
    cases hd : dec a b e with
    | none => rfl
    | some jp =>
      obtain ⟨j, p⟩ := jp
      have := pairedB_pa a b j p
      rw [dec_spec a b hd, hp] at this; cases this
  | gd j q =>
    simp only [inPS] at hx
    simp only [hd4, prv, Option.some.injEq]
    cases hcj : c j <;> rw [hcj] at hx <;> cases q <;> simp_all [Ga.cfg, Ga.hd, prvG]
  | sb0 j p =>
    simp only [inPS] at hx
    have := hc j p hx
    simp only [hd4, prv, Option.some.injEq, this]
    cases p <;> rfl
  | sb1 j p =>
    simp only [inPS] at hx
    have := hc j p hx
    simp only [hd4, prv, Option.some.injEq, this]
    cases p <;> rfl
  | sb2 j p =>
    simp only [inPS] at hx
    simp only [hd4, prv, hR.nh _ hx, if_false, prvR_eq D R hR.uh hx, Option.map_some, lift2,
      dec_pa a b hinj]
  | fc i =>
    simp only [hd4]
    induction i using Fin.lastCases with
    | last => simp [prv]
    | cast j => simp [prv, prvG]
  | bc i =>
    simp only [hd4]
    induction i using Fin.cases with
    | zero => simp [prv]
    | succ j => simp [prv, prvG]

lemma lift0_mem {e : E} (he : e ∈ R) : lift0 a b e ∈ PS a b c R := by
  rw [mem_PS]; unfold lift0
  cases hd : dec a b e with
  | none => exact ⟨he, dec_none a b hd⟩
  | some jp => obtain ⟨j, p⟩ := jp; simp only [inPS]; rw [dec_spec a b hd]; exact he

lemma lift2_mem {e : E} (he : e ∈ R) : lift2 a b e ∈ PS a b c R := by
  rw [mem_PS]; unfold lift2
  cases hd : dec a b e with
  | none => exact ⟨he, dec_none a b hd⟩
  | some jp => obtain ⟨j, p⟩ := jp; simp only [inPS]; rw [dec_spec a b hd]; exact he

lemma nxt_hd {x : A4 E r} (hx : x ∈ PS a b c R) (hsnk : hd4 D s a b x ≠ snk) :
    ∃ y, nxt D t a b R c (hd4 D s a b x) = some y ∧ y ∈ PS a b c R := by
  -- the successor of an old node `v ≠ t` on `R`
  have hov : ∀ v : V, (v = s ∨ ∃ e ∈ R, D.head e = v) →
      ∃ y, nxt D t a b R c (o v) = some y ∧ y ∈ PS a b c R := by
    intro v hv
    by_cases hvt : v = t
    · subst hvt; exact ⟨.bc (Fin.last r), by simp [nxt], by simp [mem_PS, inPS]⟩
    · obtain ⟨e, he, hev⟩ : ∃ e ∈ R, D.tail e = v := by
        rcases hv with rfl | ⟨e, he, rfl⟩
        · exact hR.st
        · exact hR.succ e he hvt
      refine ⟨lift0 a b e, ?_, lift0_mem D s t a b hinj R c hR hc he⟩
      simp only [nxt, hvt, if_false]
      rw [← hev, nxtR_eq D R hR.ut he]; rfl
  have hmem := (mem_PS a b).1 hx
  cases x with
  | old e =>
    obtain ⟨he, hp⟩ := hmem
    simp only [hd4, hp, Bool.false_eq_true, if_false]
    exact hov _ (Or.inr ⟨e, he, rfl⟩)
  | gd j q =>
    simp only [inPS] at hmem
    simp only [hd4, nxt, Option.some.injEq, exists_eq_left', mem_PS]
    cases hcj : c j <;> rw [hcj] at hmem <;> cases q <;>
      simp_all [Ga.cfg, Ga.hd, nxtG, inPS]
  | sb0 j p =>
    have := hc j p hmem
    simp only [hd4, nxt, Option.some.injEq, exists_eq_left', mem_PS, this]
    cases p <;> simpa [nxtG, inPS, u1r] using hmem
  | sb1 j p =>
    have := hc j p hmem
    simp only [hd4, nxt, Option.some.injEq, exists_eq_left', mem_PS, this]
    cases p <;> simpa [nxtG, inPS, u2r] using hmem
  | sb2 j p =>
    simp only [hd4]
    exact hov _ (Or.inr ⟨_, hmem, rfl⟩)
  | fc i =>
    simp only [hd4]
    induction i using Fin.lastCases with
    | last => simp only [fwdIn_last]; exact hov s (Or.inl rfl)
    | cast j =>
      simp only [fwdIn_castSucc, nxt, Option.some.injEq, exists_eq_left', mem_PS]
      cases hcj : c j <;> simp [hcj, nxtG, inPS, Ga.cfg]
  | bc i =>
    simp only [hd4] at hsnk ⊢
    induction i using Fin.cases with
    | zero => simp at hsnk
    | succ j =>
      simp only [bwdIn_succ, nxt, Option.some.injEq, exists_eq_left', mem_PS]
      cases hcj : c j <;> simp [hcj, nxtG, inPS, Ga.cfg]

lemma prv_tl {x : A4 E r} (hx : x ∈ PS a b c R) (hsrc : tl4 D t a b x ≠ src) :
    ∃ y, prv D s a b R c (tl4 D t a b x) = some y ∧ y ∈ PS a b c R := by
  have hov : ∀ v : V, (v = t ∨ ∃ e ∈ R, D.tail e = v) →
      ∃ y, prv D s a b R c (o v) = some y ∧ y ∈ PS a b c R := by
    intro v hv
    by_cases hvs : v = s
    · subst hvs; exact ⟨.fc (Fin.last r), by simp [prv], by simp [mem_PS, inPS]⟩
    · obtain ⟨e, he, hev⟩ : ∃ e ∈ R, D.head e = v := by
        rcases hv with rfl | ⟨e, he, rfl⟩
        · -- an arc of `R` enters `t`
          obtain ⟨π, hπ⟩ := hR.pot
          obtain ⟨e0, he0, _⟩ := hR.st
          obtain ⟨e, he, hmax⟩ := Finset.exists_max_image R (fun e => π (D.head e)) ⟨e0, he0⟩
          refine ⟨e, he, ?_⟩
          by_contra hne
          obtain ⟨f, hf, hft⟩ := hR.succ e he hne
          have h1 := hmax f hf
          have h2 := hπ f hf
          rw [hft] at h2; omega
        · exact hR.pred e he hvs
      refine ⟨lift2 a b e, ?_, lift2_mem D s t a b hinj R c hR hc he⟩
      simp only [prv, hvs, if_false]
      rw [← hev, prvR_eq D R hR.uh he]; rfl
  have hmem := (mem_PS a b).1 hx
  cases x with
  | old e =>
    obtain ⟨he, hp⟩ := hmem
    simp only [tl4]
    exact hov _ (Or.inr ⟨e, he, rfl⟩)
  | gd j q =>
    simp only [inPS] at hmem
    simp only [tl4, prv, Option.some.injEq, exists_eq_left', mem_PS]
    cases hcj : c j <;> rw [hcj] at hmem <;> cases q <;>
      simp_all [Ga.cfg, Ga.tl, prvG, inPS]
  | sb0 j p =>
    simp only [tl4]
    exact hov _ (Or.inr ⟨_, hmem, rfl⟩)
  | sb1 j p =>
    have := hc j p hmem
    simp only [tl4, prv, Option.some.injEq, exists_eq_left', mem_PS, this]
    cases p <;> simpa [prvG, inPS, u1r] using hmem
  | sb2 j p =>
    have := hc j p hmem
    simp only [tl4, prv, Option.some.injEq, exists_eq_left', mem_PS, this]
    cases p <;> simpa [prvG, inPS, u2r] using hmem
  | fc i =>
    simp only [tl4] at hsrc ⊢
    induction i using Fin.cases with
    | zero => simp at hsrc
    | succ j =>
      simp only [fwdOut_succ, prv, Option.some.injEq, exists_eq_left', mem_PS]
      cases hcj : c j <;> simp [hcj, prvG, inPS, Ga.cfg]
  | bc i =>
    simp only [tl4]
    induction i using Fin.lastCases with
    | last => simp only [bwdOut_last]; exact hov t (Or.inl rfl)
    | cast j =>
      simp only [bwdOut_castSucc, prv, Option.some.injEq, exists_eq_left', mem_PS]
      cases hcj : c j <;> simp [hcj, prvG, inPS, Ga.cfg]

end proper

end IC4

end

-- ===== Solutions/ICC4c.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl IdentifyControl.SwitchGadget

namespace IC4

section proper2

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (D : Digraph V E) (s t : V) {r : ℕ} (a b : Fin r → E)

open N4 A4

@[simp] lemma D4_tail : (D4 D s t a b).tail = tl4 D t a b := rfl
@[simp] lemma D4_head : (D4 D s t a b).head = hd4 D s a b := rfl

/-- The potential of a proper path. -/
def potN (c : Fin r → Bool) (π : V → ℕ) (M : ℕ) : N4 V r → ℕ
  | .src => 0
  | .o v => 4 * r + 1 + 3 * π v
  | .snk => (4 * r + 4 + 3 * M) + 4 * r + 1
  | .g j q =>
    let B := 4 * r + 4 + 3 * M
    let bw := fun k : ℕ => B + 4 * (r - 1 - j.val) + k
    let sv := fun (e : E) (k : ℕ) => 4 * r + 1 + 3 * π (D.tail e) + k
    match q with
    | .S => 4 * j.val + 1
    | .T => 4 * j.val + 4
    | .S' => bw 1
    | .T' => bw 4
    | .U3 => if c j then bw 3 else 4 * j.val + 2
    | .U3' => if c j then 4 * j.val + 2 else bw 3
    | .U1' => if c j then sv (b j) 1 else 4 * j.val + 3
    | .U1 => if c j then 4 * j.val + 3 else sv (a j) 1
    | .U2' => if c j then sv (b j) 2 else bw 2
    | .U2 => if c j then bw 2 else sv (a j) 2

variable (hinj : ∀ j p j' p', pa a b j p = pa a b j' p' → j = j' ∧ p = p')
  (R : Finset E) (c : Fin r → Bool)
  (hR : ICT.Loc D s t R) (hc : ∀ j p, pa a b j p ∈ R → c j = p)
include hinj hR hc

theorem loc_PS : ICT.Loc (D4 D s t a b) .src .snk (PS a b c R) := by
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy h
    have h1 := nxt_tl D s t a b hinj R c hR hc hx
    have h2 := nxt_tl D s t a b hinj R c hR hc hy
    simp only [D4_tail] at h
    rw [h, h2] at h1
    exact (Option.some.inj h1).symm
  · intro x hx y hy h
    have h1 := prv_hd D s t a b hinj R c hR hc hx
    have h2 := prv_hd D s t a b hinj R c hR hc hy
    simp only [D4_head] at h
    rw [h, h2] at h1
    exact (Option.some.inj h1).symm
  · exact ⟨.fc 0, by simp [mem_PS, inPS], by simp [tl4]⟩
  · intro x _; exact hd_ne_src D s a b x
  · intro x _; exact tl_ne_snk D t a b x
  · intro x hx hne
    obtain ⟨y, hy, hyP⟩ := nxt_hd D s t a b hinj R c hR hc hx hne
    exact ⟨y, hyP, tl_nxt D t a b R c hy⟩
  · intro x hx hne
    obtain ⟨y, hy, hyP⟩ := prv_tl D s t a b hinj R c hR hc hx hne
    exact ⟨y, hyP, hd_prv D s a b R c hy⟩
  · obtain ⟨π, hπ⟩ := hR.pot
    set M := Finset.univ.sup π with hM
    have hle : ∀ v, π v ≤ M := fun v => Finset.le_sup (f := π) (Finset.mem_univ v)
    refine ⟨potN D a b c π M, ?_⟩
    intro x hx
    rw [mem_PS] at hx
    simp only [D4_tail, D4_head]
    cases x with
    | old e =>
      obtain ⟨he, hp⟩ := hx
      have := hπ e he
      simp [tl4, hd4, hp, potN]; omega
    | gd j q =>
      simp only [inPS] at hx
      have hj := j.isLt
      simp only [tl4, hd4, potN]
      cases hcj : c j <;> rw [hcj] at hx <;> cases q <;> simp_all [Ga.cfg, Ga.tl, Ga.hd] <;> omega
    | sb0 j p =>
      simp only [inPS] at hx
      have := hc j p hx
      simp only [tl4, hd4, potN, this]
      cases p <;> simp [u1r, pa] <;> omega
    | sb1 j p =>
      simp only [inPS] at hx
      have := hc j p hx
      simp only [tl4, hd4, potN, this]
      cases p <;> simp [u1r, u2r, pa] <;> omega
    | sb2 j p =>
      simp only [inPS] at hx
      have := hc j p hx
      have h2 := hπ _ hx
      cases p <;> simp only [pa_false, pa_true] at h2 <;>
        simp [tl4, hd4, potN, this, u2r, pa] <;> omega
    | fc i =>
      have hi := i.isLt
      simp only [tl4, hd4, fwdOut, fwdIn]
      split_ifs <;> simp [potN] <;> omega
    | bc i =>
      have hi := i.isLt
      have := hle t
      simp only [tl4, hd4, bwdOut, bwdIn]
      split_ifs <;> simp [potN] <;> omega

end proper2

end IC4

end

-- ===== Solutions/ICC4d.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl IdentifyControl.SwitchGadget

/-! # Theorem C.4: enumeration of the arcs at gadget nodes -/

namespace IC4

section enum

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (D : Digraph V E) (s t : V) {r : ℕ} (a b : Fin r → E)

open N4 A4

lemma tl_S {x : A4 E r} {j : Fin r} : tl4 D t a b x = g j .S ↔ x = .gd j .sU3 ∨ x = .gd j .sU3' := by
  rw [tl_eq_g]
  constructor
  · rintro (⟨q', rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;>
      first | (cases q' <;> simp_all [Ga.tl]) | (cases p <;> simp_all [u1r, u2r]) | simp_all
  · rintro (rfl | rfl) <;> simp [Ga.tl, u1r, u2r]

lemma tl_U3 {x : A4 E r} {j : Fin r} : tl4 D t a b x = g j .U3 ↔ x = .gd j .u3U1' ∨ x = .gd j .u3T' := by
  rw [tl_eq_g]
  constructor
  · rintro (⟨q', rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;>
      first | (cases q' <;> simp_all [Ga.tl]) | (cases p <;> simp_all [u1r, u2r]) | simp_all
  · rintro (rfl | rfl) <;> simp [Ga.tl, u1r, u2r]

lemma tl_U3p {x : A4 E r} {j : Fin r} : tl4 D t a b x = g j .U3' ↔ x = .gd j .u3'U1 ∨ x = .gd j .u3'T' := by
  rw [tl_eq_g]
  constructor
  · rintro (⟨q', rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;>
      first | (cases q' <;> simp_all [Ga.tl]) | (cases p <;> simp_all [u1r, u2r]) | simp_all
  · rintro (rfl | rfl) <;> simp [Ga.tl, u1r, u2r]

lemma tl_U1p {x : A4 E r} {j : Fin r} : tl4 D t a b x = g j .U1' ↔ x = .gd j .u1'T ∨ x = .sb1 j true := by
  rw [tl_eq_g]
  constructor
  · rintro (⟨q', rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;>
      first | (cases q' <;> simp_all [Ga.tl]) | (cases p <;> simp_all [u1r, u2r]) | simp_all
  · rintro (rfl | rfl) <;> simp [Ga.tl, u1r, u2r]

lemma tl_U1 {x : A4 E r} {j : Fin r} : tl4 D t a b x = g j .U1 ↔ x = .gd j .u1T ∨ x = .sb1 j false := by
  rw [tl_eq_g]
  constructor
  · rintro (⟨q', rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;>
      first | (cases q' <;> simp_all [Ga.tl]) | (cases p <;> simp_all [u1r, u2r]) | simp_all
  · rintro (rfl | rfl) <;> simp [Ga.tl, u1r, u2r]

lemma tl_U2 {x : A4 E r} {j : Fin r} : tl4 D t a b x = g j .U2 ↔ x = .gd j .u2U3 ∨ x = .sb2 j false := by
  rw [tl_eq_g]
  constructor
  · rintro (⟨q', rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;>
      first | (cases q' <;> simp_all [Ga.tl]) | (cases p <;> simp_all [u1r, u2r]) | simp_all
  · rintro (rfl | rfl) <;> simp [Ga.tl, u1r, u2r]

lemma tl_U2p {x : A4 E r} {j : Fin r} : tl4 D t a b x = g j .U2' ↔ x = .gd j .u2'U3' ∨ x = .sb2 j true := by
  rw [tl_eq_g]
  constructor
  · rintro (⟨q', rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;>
      first | (cases q' <;> simp_all [Ga.tl]) | (cases p <;> simp_all [u1r, u2r]) | simp_all
  · rintro (rfl | rfl) <;> simp [Ga.tl, u1r, u2r]

lemma tl_Sp {x : A4 E r} {j : Fin r} : tl4 D t a b x = g j .S' ↔ x = .gd j .s'U2' ∨ x = .gd j .s'U2 := by
  rw [tl_eq_g]
  constructor
  · rintro (⟨q', rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;>
      first | (cases q' <;> simp_all [Ga.tl]) | (cases p <;> simp_all [u1r, u2r]) | simp_all
  · rintro (rfl | rfl) <;> simp [Ga.tl, u1r, u2r]

lemma hd_Tp {x : A4 E r} {j : Fin r} : hd4 D s a b x = g j .T' ↔ x = .gd j .u3T' ∨ x = .gd j .u3'T' := by
  rw [hd_eq_g]
  constructor
  · rintro (⟨q', rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;>
      first | (cases q' <;> simp_all [Ga.hd]) | (cases p <;> simp_all [u1r, u2r]) | simp_all
  · rintro (rfl | rfl) <;> simp [Ga.hd, u1r, u2r]

lemma hd_U3p {x : A4 E r} {j : Fin r} : hd4 D s a b x = g j .U3' ↔ x = .gd j .sU3' ∨ x = .gd j .u2'U3' := by
  rw [hd_eq_g]
  constructor
  · rintro (⟨q', rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;>
      first | (cases q' <;> simp_all [Ga.hd]) | (cases p <;> simp_all [u1r, u2r]) | simp_all
  · rintro (rfl | rfl) <;> simp [Ga.hd, u1r, u2r]

lemma hd_U3 {x : A4 E r} {j : Fin r} : hd4 D s a b x = g j .U3 ↔ x = .gd j .sU3 ∨ x = .gd j .u2U3 := by
  rw [hd_eq_g]
  constructor
  · rintro (⟨q', rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;>
      first | (cases q' <;> simp_all [Ga.hd]) | (cases p <;> simp_all [u1r, u2r]) | simp_all
  · rintro (rfl | rfl) <;> simp [Ga.hd, u1r, u2r]

lemma hd_U2p {x : A4 E r} {j : Fin r} : hd4 D s a b x = g j .U2' ↔ x = .gd j .s'U2' ∨ x = .sb1 j true := by
  rw [hd_eq_g]
  constructor
  · rintro (⟨q', rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;>
      first | (cases q' <;> simp_all [Ga.hd]) | (cases p <;> simp_all [u1r, u2r]) | simp_all
  · rintro (rfl | rfl) <;> simp [Ga.hd, u1r, u2r]

lemma hd_U2 {x : A4 E r} {j : Fin r} : hd4 D s a b x = g j .U2 ↔ x = .gd j .s'U2 ∨ x = .sb1 j false := by
  rw [hd_eq_g]
  constructor
  · rintro (⟨q', rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;>
      first | (cases q' <;> simp_all [Ga.hd]) | (cases p <;> simp_all [u1r, u2r]) | simp_all
  · rintro (rfl | rfl) <;> simp [Ga.hd, u1r, u2r]

lemma hd_U1 {x : A4 E r} {j : Fin r} : hd4 D s a b x = g j .U1 ↔ x = .gd j .u3'U1 ∨ x = .sb0 j false := by
  rw [hd_eq_g]
  constructor
  · rintro (⟨q', rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;>
      first | (cases q' <;> simp_all [Ga.hd]) | (cases p <;> simp_all [u1r, u2r]) | simp_all
  · rintro (rfl | rfl) <;> simp [Ga.hd, u1r, u2r]

lemma hd_U1p {x : A4 E r} {j : Fin r} : hd4 D s a b x = g j .U1' ↔ x = .gd j .u3U1' ∨ x = .sb0 j true := by
  rw [hd_eq_g]
  constructor
  · rintro (⟨q', rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;>
      first | (cases q' <;> simp_all [Ga.hd]) | (cases p <;> simp_all [u1r, u2r]) | simp_all
  · rintro (rfl | rfl) <;> simp [Ga.hd, u1r, u2r]

lemma hd_T {x : A4 E r} {j : Fin r} : hd4 D s a b x = g j .T ↔ x = .gd j .u1'T ∨ x = .gd j .u1T := by
  rw [hd_eq_g]
  constructor
  · rintro (⟨q', rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;>
      first | (cases q' <;> simp_all [Ga.hd]) | (cases p <;> simp_all [u1r, u2r]) | simp_all
  · rintro (rfl | rfl) <;> simp [Ga.hd, u1r, u2r]

lemma tl_T {x : A4 E r} {j : Fin r} : tl4 D t a b x = g j .T ↔ x = .fc j.succ := by
  rw [tl_eq_g]
  constructor
  · rintro (⟨q', rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;>
      first | (cases q' <;> simp_all [Ga.tl]) | (cases p <;> simp_all [u1r, u2r]) | simp_all
  · rintro rfl; simp
lemma tl_Tp {x : A4 E r} {j : Fin r} : tl4 D t a b x = g j .T' ↔ x = .bc j.castSucc := by
  rw [tl_eq_g]
  constructor
  · rintro (⟨q', rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;>
      first | (cases q' <;> simp_all [Ga.tl]) | (cases p <;> simp_all [u1r, u2r]) | simp_all
  · rintro rfl; simp
lemma hd_S {x : A4 E r} {j : Fin r} : hd4 D s a b x = g j .S ↔ x = .fc j.castSucc := by
  rw [hd_eq_g]
  constructor
  · rintro (⟨q', rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;>
      first | (cases q' <;> simp_all [Ga.hd]) | (cases p <;> simp_all [u1r, u2r]) | simp_all
  · rintro rfl; simp
lemma hd_Sp {x : A4 E r} {j : Fin r} : hd4 D s a b x = g j .S' ↔ x = .bc j.succ := by
  rw [hd_eq_g]
  constructor
  · rintro (⟨q', rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨p, rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;>
      first | (cases q' <;> simp_all [Ga.hd]) | (cases p <;> simp_all [u1r, u2r]) | simp_all
  · rintro rfl; simp

end enum

end IC4

end

-- ===== Solutions/ICC4e.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl IdentifyControl.SwitchGadget

/-! # Theorem C.4: classification of `s'`-`t'`-paths (Lemmas C.5, C.6, C.8) -/

namespace IC4

/-- The gadget arcs of the four direct `s_i`-`t'_i` paths (Lemma C.5 (3)): side `p` (start with
`(s_i, u_{i3})` for `false`, `(s_i, u'_{i3})` for `true`) and short/long `ℓ`. -/
def dir : Bool → Bool → Ga → Bool
  | false, false, .sU3 => true | false, false, .u3T' => true
  | true, false, .sU3' => true | true, false, .u3'T' => true
  | false, true, .sU3 => true | false, true, .u3U1' => true
  | false, true, .u2'U3' => true | false, true, .u3'T' => true
  | true, true, .sU3' => true | true, true, .u3'U1 => true
  | true, true, .u2U3 => true | true, true, .u3T' => true
  | _, _, _ => false

lemma dir_succ : ∀ (p ℓ : Bool) (q : Ga), dir p ℓ q = true → q.hd ≠ .T' →
    (∃ q', dir p ℓ q' = true ∧ q'.tl = q.hd) ∨ (ℓ = true ∧ q.hd = u1r (!p)) := by decide
lemma dir_sb1 : ∀ p : Bool, ∃ q', dir p true q' = true ∧ q'.tl = u2r (!p) := by decide
lemma dir_start : ∀ p ℓ : Bool, dir p ℓ (if p then .sU3' else .sU3) = true := by decide
lemma cfg_start : ∀ b : Bool, Ga.cfg b (if b then .sU3' else .sU3) = true := by decide
lemma cfg_startB : ∀ b : Bool, Ga.cfg b (if b then .s'U2 else .s'U2') = true := by decide
lemma tl_start : ∀ b : Bool, (if b then Ga.sU3' else Ga.sU3).tl = .S := by decide
lemma tl_startB : ∀ b : Bool, (if b then Ga.s'U2 else Ga.s'U2').tl = .S' := by decide

section classify

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (D : Digraph V E) (s t : V) {r : ℕ} (a b : Fin r → E)

open N4 A4

/-- Arcs of a non-proper path: configured gadgets `j < i`, then a direct path through `G_i`. -/
def inNP (i : Fin r) (c : Fin r → Bool) (p ℓ : Bool) : A4 E r → Prop
  | .old _ => False
  | .gd j q => (j.val < i.val ∧ Ga.cfg (c j) q = true) ∨ (j = i ∧ dir p ℓ q = true)
  | .sb0 _ _ => False
  | .sb1 j p' => j = i ∧ ℓ = true ∧ p' = !p
  | .sb2 _ _ => False
  | .fc i' => i'.val ≤ i.val
  | .bc i' => i'.val ≤ i.val

instance (i : Fin r) (c : Fin r → Bool) (p ℓ : Bool) : DecidablePred (inNP (E := E) i c p ℓ) := by
  intro x; cases x <;> simp only [inNP] <;> infer_instance

def NP (i : Fin r) (c : Fin r → Bool) (p ℓ : Bool) : Finset (A4 E r) :=
  Finset.univ.filter (inNP i c p ℓ)

lemma mem_NP {i : Fin r} {c : Fin r → Bool} {p ℓ : Bool} {x : A4 E r} :
    x ∈ NP i c p ℓ ↔ inNP i c p ℓ x := by simp [NP]

lemma NP_closed (i : Fin r) (c : Fin r → Bool) (p ℓ : Bool) :
    ∀ x ∈ NP i c p ℓ, hd4 D s a b x ≠ snk → ∃ y ∈ NP i c p ℓ, tl4 D t a b y = hd4 D s a b x := by
  intro x hx hsnk
  rw [mem_NP] at hx
  cases x with
  | old e => exact hx.elim
  | sb0 j p' => exact hx.elim
  | sb2 j p' => exact hx.elim
  | gd j q =>
    rcases hx with ⟨hj, hq⟩ | ⟨rfl, hq⟩
    · by_cases hT : q.hd = .T
      · refine ⟨.fc j.succ, ?_, ?_⟩
        · rw [mem_NP]; simp only [inNP, Fin.val_succ]; omega
        · simp [tl4, hd4, hT]
      by_cases hT' : q.hd = .T'
      · refine ⟨.bc j.castSucc, ?_, ?_⟩
        · rw [mem_NP]; simp only [inNP, Fin.coe_castSucc]; omega
        · simp [tl4, hd4, hT']
      obtain ⟨q', hq', hq't⟩ := cfg_succ _ q hq hT hT'
      exact ⟨.gd j q', by rw [mem_NP]; exact Or.inl ⟨hj, hq'⟩, by simp [tl4, hd4, hq't]⟩
    · by_cases hT' : q.hd = .T'
      · refine ⟨.bc j.castSucc, ?_, ?_⟩
        · rw [mem_NP]; simp only [inNP, Fin.coe_castSucc]; omega
        · simp [tl4, hd4, hT']
      rcases dir_succ p ℓ q hq hT' with ⟨q', hq', hq't⟩ | ⟨hℓ, hh⟩
      · exact ⟨.gd j q', by rw [mem_NP]; exact Or.inr ⟨rfl, hq'⟩, by simp [tl4, hd4, hq't]⟩
      · exact ⟨.sb1 j (!p), by rw [mem_NP]; exact ⟨rfl, hℓ, rfl⟩, by simp [tl4, hd4, hh]⟩
  | sb1 j p' =>
    obtain ⟨rfl, hℓ, rfl⟩ := hx
    subst hℓ
    obtain ⟨q', hq', hq't⟩ := dir_sb1 p
    exact ⟨.gd j q', by rw [mem_NP]; exact Or.inr ⟨rfl, hq'⟩, by simp [tl4, hd4, hq't]⟩
  | fc i' =>
    simp only [inNP] at hx
    have hi' : i'.val < r := by omega
    obtain ⟨j', rfl⟩ : ∃ j' : Fin r, i' = j'.castSucc := ⟨⟨i'.val, hi'⟩, Fin.ext rfl⟩
    simp only [Fin.coe_castSucc] at hx
    rcases Nat.lt_or_eq_of_le hx with hlt | heq
    · refine ⟨.gd j' (if c j' then .sU3' else .sU3), ?_, ?_⟩
      · rw [mem_NP]; exact Or.inl ⟨hlt, cfg_start _⟩
      · simp [tl4, hd4, tl_start]
    · have : j' = i := Fin.ext heq
      subst this
      refine ⟨.gd j' (if p then .sU3' else .sU3), ?_, ?_⟩
      · rw [mem_NP]; exact Or.inr ⟨rfl, dir_start _ _⟩
      · simp [tl4, hd4, tl_start]
  | bc i' =>
    simp only [inNP] at hx
    induction i' using Fin.cases with
    | zero => simp [hd4] at hsnk
    | succ j' =>
      simp only [Fin.val_succ] at hx
      refine ⟨.gd j' (if c j' then .s'U2 else .s'U2'), ?_, ?_⟩
      · rw [mem_NP]; exact Or.inl ⟨by omega, cfg_startB _⟩
      · simp [tl4, hd4, tl_startB]

variable {D s t a b} {P : Finset (A4 E r)} (hP : ICT.Loc (D4 D s t a b) .src .snk P)
include hP

lemma Psucc {x : A4 E r} (hx : x ∈ P) (h : hd4 D s a b x ≠ snk) :
    ∃ y ∈ P, tl4 D t a b y = hd4 D s a b x := hP.succ x hx h
lemma Ppred {x : A4 E r} (hx : x ∈ P) (h : tl4 D t a b x ≠ src) :
    ∃ y ∈ P, hd4 D s a b y = tl4 D t a b x := hP.pred x hx h
lemma Put {x y : A4 E r} (hx : x ∈ P) (hy : y ∈ P) (h : tl4 D t a b x = tl4 D t a b y) : x = y :=
  hP.ut x hx y hy h
lemma Puh {x y : A4 E r} (hx : x ∈ P) (hy : y ∈ P) (h : hd4 D s a b x = hd4 D s a b y) : x = y :=
  hP.uh x hx y hy h

lemma eq_NP {i : Fin r} {c : Fin r → Bool} {p ℓ : Bool} (hsub : NP i c p ℓ ⊆ P) : P = NP i c p ℓ :=
  (ICT.eq_of_closed _ hP hsub ⟨.fc 0, by rw [mem_NP]; simp [inNP], by simp [tl4]⟩
    (fun x hx h => NP_closed D s t a b i c p ℓ x hx h)).symm

lemma step (i : Fin r) (c : Fin r → Bool)
    (hpre : ∀ i' : Fin (r + 1), i'.val ≤ i.val → .fc i' ∈ P ∧ .bc i' ∈ P)
    (hcfg : ∀ j : Fin r, j.val < i.val → ∀ q, Ga.cfg (c j) q = true → .gd j q ∈ P) :
    (∃ p ℓ, P = NP i c p ℓ) ∨
      ∃ bb : Bool, (∀ q, Ga.cfg bb q = true → .gd i q ∈ P) ∧ .fc i.succ ∈ P ∧ .bc i.succ ∈ P := by
  have hF := (hpre i.castSucc (by simp)).1
  have hB := (hpre i.castSucc (by simp)).2
  -- `NP ⊆ P` from the direct arcs
  have hsub : ∀ p ℓ, (∀ q, dir p ℓ q = true → .gd i q ∈ P) → (ℓ = true → .sb1 i (!p) ∈ P) →
      NP i c p ℓ ⊆ P := by
    intro p ℓ hd hs x hx
    rw [mem_NP] at hx
    cases x with
    | old e => exact hx.elim
    | sb0 j p' => exact hx.elim
    | sb2 j p' => exact hx.elim
    | gd j q =>
      rcases hx with ⟨hj, hq⟩ | ⟨rfl, hq⟩
      · exact hcfg j hj q hq
      · exact hd q hq
    | sb1 j p' => obtain ⟨rfl, hℓ, rfl⟩ := hx; exact hs hℓ
    | fc i' => exact (hpre i' hx).1
    | bc i' => exact (hpre i' hx).2
  obtain ⟨y, hy, hyt⟩ := Psucc hP hF (by simp [hd4])
  simp only [hd4, fwdIn_castSucc] at hyt
  obtain ⟨z, hz, hzh⟩ := Ppred hP hB (by simp [tl4])
  simp only [tl4, bwdOut_castSucc] at hzh
  rcases (tl_S D t a b).1 hyt with rfl | rfl
  · -- side `false`
    obtain ⟨w, hw, hwt⟩ := Psucc hP hy (by simp [hd4, Ga.hd])
    simp only [hd4, Ga.hd] at hwt
    rcases (tl_U3 D t a b).1 hwt with rfl | rfl
    · rcases (hd_Tp D s a b).1 hzh with rfl | rfl
      · exact absurd (Put hP hw hz (by simp [tl4, Ga.tl])) (by simp)
      obtain ⟨z', hz', hz'h⟩ := Ppred hP hz (by simp [tl4])
      simp only [tl4, Ga.tl] at hz'h
      rcases (hd_U3p D s a b).1 hz'h with rfl | rfl
      · exact absurd (Put hP hy hz' (by simp [tl4, Ga.tl])) (by simp)
      obtain ⟨z'', hz'', hz''h⟩ := Ppred hP hz' (by simp [tl4])
      simp only [tl4, Ga.tl] at hz''h
      rcases (hd_U2p D s a b).1 hz''h with rfl | rfl
      · obtain ⟨w', hw', hw't⟩ := Psucc hP hw (by simp [hd4])
        simp only [hd4, Ga.hd] at hw't
        rcases (tl_U1p D t a b).1 hw't with rfl | rfl
        · obtain ⟨f, hf, hft⟩ := Psucc hP hw' (by simp [hd4])
          simp only [hd4, Ga.hd] at hft
          obtain rfl := (tl_T D t a b).1 hft
          obtain ⟨f', hf', hf'h⟩ := Ppred hP hz'' (by simp [tl4])
          simp only [tl4, Ga.tl] at hf'h
          obtain rfl := (hd_Sp D s a b).1 hf'h
          refine Or.inr ⟨false, ?_, hf, hf'⟩
          intro q hq; cases q <;> simp [Ga.cfg] at hq <;> assumption
        · exact absurd (Puh hP hw' hz'' (by simp [hd4, Ga.hd, u2r])) (by simp)
      · exact Or.inl ⟨false, true, eq_NP hP (hsub false true
          (fun q hq => by cases q <;> simp [dir] at hq <;> assumption) (fun _ => hz''))⟩
    · exact Or.inl ⟨false, false, eq_NP hP (hsub false false
        (fun q hq => by cases q <;> simp [dir] at hq <;> assumption) (fun h => by simp at h))⟩
  · -- side `true`
    obtain ⟨w, hw, hwt⟩ := Psucc hP hy (by simp [hd4, Ga.hd])
    simp only [hd4, Ga.hd] at hwt
    rcases (tl_U3p D t a b).1 hwt with rfl | rfl
    · rcases (hd_Tp D s a b).1 hzh with rfl | rfl
      swap
      · exact absurd (Put hP hw hz (by simp [tl4, Ga.tl])) (by simp)
      obtain ⟨z', hz', hz'h⟩ := Ppred hP hz (by simp [tl4])
      simp only [tl4, Ga.tl] at hz'h
      rcases (hd_U3 D s a b).1 hz'h with rfl | rfl
      · exact absurd (Put hP hy hz' (by simp [tl4, Ga.tl])) (by simp)
      obtain ⟨z'', hz'', hz''h⟩ := Ppred hP hz' (by simp [tl4])
      simp only [tl4, Ga.tl] at hz''h
      rcases (hd_U2 D s a b).1 hz''h with rfl | rfl
      · obtain ⟨w', hw', hw't⟩ := Psucc hP hw (by simp [hd4])
        simp only [hd4, Ga.hd] at hw't
        rcases (tl_U1 D t a b).1 hw't with rfl | rfl
        · obtain ⟨f, hf, hft⟩ := Psucc hP hw' (by simp [hd4])
          simp only [hd4, Ga.hd] at hft
          obtain rfl := (tl_T D t a b).1 hft
          obtain ⟨f', hf', hf'h⟩ := Ppred hP hz'' (by simp [tl4])
          simp only [tl4, Ga.tl] at hf'h
          obtain rfl := (hd_Sp D s a b).1 hf'h
          refine Or.inr ⟨true, ?_, hf, hf'⟩
          intro q hq; cases q <;> simp [Ga.cfg] at hq <;> assumption
        · exact absurd (Puh hP hw' hz'' (by simp [hd4, Ga.hd, u2r])) (by simp)
      · exact Or.inl ⟨true, true, eq_NP hP (hsub true true
          (fun q hq => by cases q <;> simp [dir] at hq <;> assumption) (fun _ => hz''))⟩
    · exact Or.inl ⟨true, false, eq_NP hP (hsub true false
        (fun q hq => by cases q <;> simp [dir] at hq <;> assumption) (fun h => by simp at h))⟩

lemma peel : ∀ k : ℕ, k ≤ r → (∃ i c p ℓ, P = NP i c p ℓ) ∨
    ∃ c : Fin r → Bool, (∀ i' : Fin (r + 1), i'.val ≤ k → .fc i' ∈ P ∧ .bc i' ∈ P) ∧
      (∀ j : Fin r, j.val < k → ∀ q, Ga.cfg (c j) q = true → .gd j q ∈ P) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine Or.inr ⟨fun _ => false, ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    intro i' hi'
    have : i' = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    subst this
    refine ⟨?_, ?_⟩
    · obtain ⟨x, hx, hxs⟩ := hP.st
      rw [D4_tail, tl_eq_src] at hxs; subst hxs; exact hx
    · obtain ⟨x, hx, hxs⟩ := hP.en
      rw [D4_head, hd_eq_snk] at hxs; subst hxs; exact hx
  | succ k ih =>
    intro hk
    rcases ih (by omega) with hnp | ⟨c, hpre, hcfg⟩
    · exact Or.inl hnp
    set i : Fin r := ⟨k, by omega⟩
    rcases step hP i c hpre hcfg with hnp | ⟨bb, hbb, hf, hb⟩
    · obtain ⟨p, ℓ, h⟩ := hnp; exact Or.inl ⟨i, c, p, ℓ, h⟩
    refine Or.inr ⟨Function.update c i bb, ?_, ?_⟩
    · intro i' hi'
      rcases Nat.lt_or_eq_of_le hi' with hlt | heq
      · exact hpre i' (by omega)
      · have : i' = i.succ := Fin.ext (by simp [i, heq])
        subst this; exact ⟨hf, hb⟩
    · intro j hj q hq
      by_cases hji : j = i
      · subst hji; rw [Function.update_self] at hq; exact hbb q hq
      · rw [Function.update_of_ne hji] at hq
        exact hcfg j (by
          have : j.val ≠ k := fun h => hji (Fin.ext h)
          omega) q hq

end classify

end IC4

end

-- ===== Solutions/ICC4f.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl IdentifyControl.SwitchGadget

/-! # Theorem C.4: proper paths come from paths of `D` (Lemma C.8) and the classification -/

namespace IC4

section middle

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {D : Digraph V E} {s t : V} {r : ℕ} {a b : Fin r → E}

open N4 A4

lemma dec_some_paired {e : E} {jp : Fin r × Bool} (h : dec a b e = some jp) :
    pairedB a b e = true := by
  obtain ⟨j, p⟩ := jp; rw [← dec_spec a b h]; exact pairedB_pa a b j p

lemma dec_eq_none {e : E} (h : pairedB a b e = false) : dec a b e = none := by
  cases hd : dec a b e with
  | none => rfl
  | some jp => rw [dec_some_paired hd] at h; cases h

lemma tl_lift0 (e : E) : tl4 D t a b (lift0 a b e) = o (D.tail e) := by
  unfold lift0; cases hd : dec a b e with
  | none => rfl
  | some jp => obtain ⟨j, p⟩ := jp; simp [tl4, dec_spec a b hd]

lemma hd_lift2 (e : E) : hd4 D s a b (lift2 a b e) = o (D.head e) := by
  unfold lift2; cases hd : dec a b e with
  | none => simp [hd4, dec_none a b hd]
  | some jp => obtain ⟨j, p⟩ := jp; simp [hd4, dec_spec a b hd]

lemma lift0_inj {e e' : E} (h : lift0 a b (r := r) e = lift0 a b e') : e = e' := by
  unfold lift0 at h
  cases hd : dec a b e <;> cases hd' : dec a b e' <;> rw [hd, hd'] at h
  · cases h; rfl
  · cases h
  · cases h
  · rename_i jp jp'
    obtain ⟨j, p⟩ := jp; obtain ⟨j', p'⟩ := jp'
    cases h; rw [← dec_spec a b hd, ← dec_spec a b hd']

lemma lift2_inj {e e' : E} (h : lift2 a b (r := r) e = lift2 a b e') : e = e' := by
  unfold lift2 at h
  cases hd : dec a b e <;> cases hd' : dec a b e' <;> rw [hd, hd'] at h
  · cases h; rfl
  · cases h
  · cases h
  · rename_i jp jp'
    obtain ⟨j, p⟩ := jp; obtain ⟨j', p'⟩ := jp'
    cases h; rw [← dec_spec a b hd, ← dec_spec a b hd']

variable (hinj : ∀ j p j' p', pa a b j p = pa a b j' p' → j = j' ∧ p = p')
  {P : Finset (A4 E r)} (hP : ICT.Loc (D4 D s t a b) .src .snk P) (c : Fin r → Bool)
  (hpre : ∀ i' : Fin (r + 1), .fc i' ∈ P ∧ .bc i' ∈ P)
  (hcfg : ∀ j q, Ga.cfg (c j) q = true → .gd j q ∈ P)
include hP hpre hcfg

lemma old_unpaired {e : E} (he : .old e ∈ P) : pairedB a b e = false := by
  cases h : pairedB a b e
  · rfl
  · obtain ⟨π, hπ⟩ := hP.pot
    have := hπ _ he
    simp [tl4, hd4, h] at this

lemma sb0_full {j : Fin r} {p : Bool} (h : .sb0 j p ∈ P) :
    c j = p ∧ .sb1 j p ∈ P ∧ .sb2 j p ∈ P := by
  cases p
  · have hc : c j = false := by
      cases hcj : c j
      · rfl
      · have := hcfg j .u3'U1 (by simp [hcj, Ga.cfg])
        exact absurd (Puh hP h this (by simp [hd4, Ga.hd, u1r])) (by simp)
    refine ⟨hc, ?_⟩
    obtain ⟨w, hw, hwt⟩ := Psucc hP h (by simp [hd4])
    simp only [hd4, u1r] at hwt
    rcases (tl_U1 D t a b).1 (by simpa using hwt) with rfl | rfl
    · have := hcfg j .u1'T (by simp [hc, Ga.cfg])
      exact absurd (Puh hP hw this (by simp [hd4, Ga.hd])) (by simp)
    refine ⟨hw, ?_⟩
    obtain ⟨w', hw', hw't⟩ := Psucc hP hw (by simp [hd4])
    simp only [hd4, u2r] at hw't
    rcases (tl_U2 D t a b).1 (by simpa using hw't) with rfl | rfl
    · have := hcfg j .sU3 (by simp [hc, Ga.cfg])
      exact absurd (Puh hP hw' this (by simp [hd4, Ga.hd])) (by simp)
    exact hw'
  · have hc : c j = true := by
      cases hcj : c j
      · have := hcfg j .u3U1' (by simp [hcj, Ga.cfg])
        exact absurd (Puh hP h this (by simp [hd4, Ga.hd, u1r])) (by simp)
      · rfl
    refine ⟨hc, ?_⟩
    obtain ⟨w, hw, hwt⟩ := Psucc hP h (by simp [hd4])
    simp only [hd4, u1r] at hwt
    rcases (tl_U1p D t a b).1 (by simpa using hwt) with rfl | rfl
    · have := hcfg j .u1T (by simp [hc, Ga.cfg])
      exact absurd (Puh hP hw this (by simp [hd4, Ga.hd])) (by simp)
    refine ⟨hw, ?_⟩
    obtain ⟨w', hw', hw't⟩ := Psucc hP hw (by simp [hd4])
    simp only [hd4, u2r] at hw't
    rcases (tl_U2p D t a b).1 (by simpa using hw't) with rfl | rfl
    · have := hcfg j .sU3' (by simp [hc, Ga.cfg])
      exact absurd (Puh hP hw' this (by simp [hd4, Ga.hd])) (by simp)
    exact hw'

lemma sb2_full {j : Fin r} {p : Bool} (h : .sb2 j p ∈ P) : .sb0 j p ∈ P := by
  cases p
  · have hc : c j = false := by
      cases hcj : c j
      · rfl
      · have := hcfg j .u2U3 (by simp [hcj, Ga.cfg])
        exact absurd (Put hP h this (by simp [tl4, Ga.tl, u2r])) (by simp)
    obtain ⟨w, hw, hwt⟩ := Ppred hP h (by simp [tl4])
    simp only [tl4, u2r] at hwt
    rcases (hd_U2 D s a b).1 (by simpa using hwt) with rfl | rfl
    · have := hcfg j .s'U2' (by simp [hc, Ga.cfg])
      exact absurd (Put hP hw this (by simp [tl4, Ga.tl])) (by simp)
    obtain ⟨w', hw', hw't⟩ := Ppred hP hw (by simp [tl4])
    simp only [tl4, u1r] at hw't
    rcases (hd_U1 D s a b).1 (by simpa using hw't) with rfl | rfl
    · have := hcfg j .u3'T' (by simp [hc, Ga.cfg])
      exact absurd (Put hP hw' this (by simp [tl4, Ga.tl])) (by simp)
    exact hw'
  · have hc : c j = true := by
      cases hcj : c j
      · have := hcfg j .u2'U3' (by simp [hcj, Ga.cfg])
        exact absurd (Put hP h this (by simp [tl4, Ga.tl, u2r])) (by simp)
      · rfl
    obtain ⟨w, hw, hwt⟩ := Ppred hP h (by simp [tl4])
    simp only [tl4, u2r] at hwt
    rcases (hd_U2p D s a b).1 (by simpa using hwt) with rfl | rfl
    · have := hcfg j .s'U2 (by simp [hc, Ga.cfg])
      exact absurd (Put hP hw this (by simp [tl4, Ga.tl])) (by simp)
    obtain ⟨w', hw', hw't⟩ := Ppred hP hw (by simp [tl4])
    simp only [tl4, u1r] at hw't
    rcases (hd_U1p D s a b).1 (by simpa using hw't) with rfl | rfl
    · have := hcfg j .u3T' (by simp [hc, Ga.cfg])
      exact absurd (Put hP hw' this (by simp [tl4, Ga.tl])) (by simp)
    exact hw'

/-- the arc set of `D` induced by a proper path -/
noncomputable def Rof (P : Finset (A4 E r)) : Finset E := Finset.univ.filter (fun e => lift0 a b e ∈ P)

lemma lift2_mem_iff (e : E) : lift2 a b e ∈ P ↔ lift0 a b e ∈ P := by
  unfold lift0 lift2
  cases dec a b e with
  | none => rfl
  | some jp =>
    obtain ⟨j, p⟩ := jp
    exact ⟨sb2_full hP c hpre hcfg, fun h => (sb0_full hP c hpre hcfg h).2.2⟩

include hinj

lemma lift0_pa (j : Fin r) (p : Bool) : lift0 a b (pa a b j p) = .sb0 j p := by
  unfold lift0; rw [dec_pa a b hinj]

lemma lift0_old {e : E} (h : pairedB a b e = false) : lift0 a b (r := r) e = .old e := by
  unfold lift0; rw [dec_eq_none h]

lemma loc_Rof (hst : s ≠ t) : ICT.Loc D s t (Rof (a := a) (b := b) P) := by
  have memR : ∀ e, e ∈ Rof (a := a) (b := b) P ↔ lift0 a b e ∈ P := by simp [Rof]
  have hsb : ∀ j p, .sb0 j p ∈ P → pa a b j p ∈ Rof (a := a) (b := b) P := by
    intro j p h; rw [memR, lift0_pa hinj hP c hpre hcfg]; exact h
  have hold : ∀ e, .old e ∈ P → e ∈ Rof (a := a) (b := b) P := by
    intro e h; rw [memR, lift0_old hinj hP c hpre hcfg (old_unpaired hP c hpre hcfg h)]; exact h
  refine ⟨hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he e' he' h
    rw [memR] at he he'
    exact lift0_inj (Put hP he he' (by rw [tl_lift0, tl_lift0, h]))
  · intro e he e' he' h
    rw [memR, ← lift2_mem_iff hP c hpre hcfg] at he he'
    exact lift2_inj (Puh hP he he' (by rw [hd_lift2, hd_lift2, h]))
  · obtain ⟨y, hy, hyt⟩ := Psucc hP (hpre (Fin.last r)).1 (by simp [hd4])
    simp only [hd4, fwdIn_last] at hyt
    rcases (tl_eq_o D t a b).1 hyt with ⟨e, rfl, he⟩ | ⟨j, p, rfl, he⟩ | ⟨rfl, he⟩
    · exact ⟨e, hold e hy, he⟩
    · exact ⟨_, hsb j p hy, he⟩
    · exact absurd he hst
  · intro e he hs
    rw [memR, ← lift2_mem_iff hP c hpre hcfg] at he
    have := Puh hP he (hpre (Fin.last r)).1 (by rw [hd_lift2, hs]; simp [hd4])
    unfold lift2 at this; split at this <;> simp at this
  · intro e he ht
    rw [memR] at he
    have := Put hP he (hpre (Fin.last r)).2 (by rw [tl_lift0, ht]; simp [tl4])
    unfold lift0 at this; split at this <;> simp at this
  · intro e he ht
    rw [memR, ← lift2_mem_iff hP c hpre hcfg] at he
    obtain ⟨y, hy, hyt⟩ := Psucc hP he (by rw [hd_lift2]; simp)
    rw [hd_lift2] at hyt
    rcases (tl_eq_o D t a b).1 hyt with ⟨e', rfl, he'⟩ | ⟨j, p, rfl, he'⟩ | ⟨rfl, he'⟩
    · exact ⟨e', hold e' hy, he'⟩
    · exact ⟨_, hsb j p hy, he'⟩
    · exact absurd he' ht
  · intro e he hs
    rw [memR] at he
    obtain ⟨y, hy, hyh⟩ := Ppred hP he (by rw [tl_lift0]; simp)
    rw [tl_lift0] at hyh
    rcases (hd_eq_o D s a b).1 hyh with ⟨e', rfl, _, he'⟩ | ⟨e', rfl, hp, _⟩ | ⟨j, p, rfl, he'⟩ |
        ⟨rfl, he'⟩
    · exact ⟨e', hold e' hy, he'⟩
    · rw [old_unpaired hP c hpre hcfg hy] at hp; cases hp
    · exact ⟨_, hsb j p (sb2_full hP c hpre hcfg hy), he'⟩
    · exact absurd he' hs
  · obtain ⟨π, hπ⟩ := hP.pot
    refine ⟨fun v => π (o v), ?_⟩
    intro e he
    rw [memR] at he
    unfold lift0 at he
    cases hd : dec a b e with
    | none =>
      rw [hd] at he
      have := hπ _ he
      show π (o (D.tail e)) < π (o (D.head e))
      simpa [tl4, hd4, dec_none a b hd] using this
    | some jp =>
      obtain ⟨j, p⟩ := jp
      rw [hd] at he
      obtain ⟨_, h1, h2⟩ := sb0_full hP c hpre hcfg he
      have e0 := hπ _ he; have e1 := hπ _ h1; have e2 := hπ _ h2
      simp only [D4_tail, D4_head, tl4, hd4] at e0 e1 e2
      rw [dec_spec a b hd] at e0 e2
      show π (o (D.tail e)) < π (o (D.head e))
      omega

lemma compat_Rof : ∀ j p, pa a b j p ∈ Rof (a := a) (b := b) P → c j = p := by
  intro j p h
  simp only [Rof, Finset.mem_filter, Finset.mem_univ, true_and] at h
  rw [lift0_pa hinj hP c hpre hcfg] at h
  exact (sb0_full hP c hpre hcfg h).1

lemma PS_sub : PS a b c (Rof (a := a) (b := b) P) ⊆ P := by
  intro x hx
  rw [mem_PS] at hx
  have memR : ∀ e, e ∈ Rof (a := a) (b := b) P ↔ lift0 a b e ∈ P := by simp [Rof]
  cases x with
  | old e =>
    obtain ⟨he, hp⟩ := hx
    rw [memR, lift0_old hinj hP c hpre hcfg hp] at he; exact he
  | gd j q => exact hcfg j q hx
  | sb0 j p => simp only [inPS] at hx; rw [memR, lift0_pa hinj hP c hpre hcfg] at hx; exact hx
  | sb1 j p =>
    simp only [inPS] at hx
    rw [memR, lift0_pa hinj hP c hpre hcfg] at hx; exact (sb0_full hP c hpre hcfg hx).2.1
  | sb2 j p =>
    simp only [inPS] at hx
    rw [memR, lift0_pa hinj hP c hpre hcfg] at hx; exact (sb0_full hP c hpre hcfg hx).2.2
  | fc i => exact (hpre i).1
  | bc i => exact (hpre i).2

end middle

section classification

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {D : Digraph V E} {s t : V} {r : ℕ} {a b : Fin r → E}

open N4 A4

/-- **Lemmas C.5–C.8**: every `s'`-`t'`-path of `D'` is proper, coming from a path `R` of `D` and
compatible configurations, or is one of the non-proper paths. -/
theorem classify (hst : s ≠ t) (hinj : ∀ j p j' p', pa a b j p = pa a b j' p' → j = j' ∧ p = p')
    {P : Finset (A4 E r)} (hP : ICT.Loc (D4 D s t a b) .src .snk P) :
    (∃ c R, ICT.Loc D s t R ∧ (∀ j p, pa a b j p ∈ R → c j = p) ∧ P = PS a b c R) ∨
      ∃ i c p ℓ, P = NP (E := E) i c p ℓ := by
  rcases peel hP r le_rfl with hnp | ⟨c, hpre, hcfg⟩
  · exact Or.inr hnp
  have hpre' : ∀ i' : Fin (r + 1), .fc i' ∈ P ∧ .bc i' ∈ P := fun i' => hpre i' (by omega)
  have hcfg' : ∀ j q, Ga.cfg (c j) q = true → .gd j q ∈ P := fun j q => hcfg j j.isLt q
  refine Or.inl ⟨c, Rof (a := a) (b := b) P, loc_Rof hinj hP c hpre' hcfg' hst,
    compat_Rof hinj hP c hpre' hcfg', ?_⟩
  have hR := loc_Rof hinj hP c hpre' hcfg' hst
  have hc := compat_Rof hinj hP c hpre' hcfg'
  exact (ICT.loc_sub_eq _ (loc_PS D s t a b hinj _ c hR hc) hP (PS_sub hinj hP c hpre' hcfg')).symm

end classification

end IC4

end

-- ===== Solutions/ICC4g.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl IdentifyControl.SwitchGadget

/-! # Theorem C.4: the identification equivalence -/

namespace IC4

lemma cfg_cover : ∀ q : Ga, Ga.cfg false q = true ∨ Ga.cfg true q = true := by decide
lemma dir_long : ∀ p p' ℓ' : Bool,
    dir p' ℓ' (if p then .u3'U1 else .u3U1') = true → p' = p ∧ ℓ' = true := by decide
lemma dir_long_mem : ∀ p : Bool, dir p true (if p then .u3'U1 else .u3U1') = true := by decide

section ident

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (D : Digraph V E) (s t : V) {r : ℕ} (a b : Fin r → E)

open N4 A4


/-- identifying sets for valid paths, phrased with arc sets -/
def IdentV (s t : V) (F : Set (Finset E)) (T : Finset E) : Prop :=
  ∀ R R', D.IsValidPath s t F R → D.IsValidPath s t F R' → R ≠ R' → ∃ e ∈ T, ¬ (e ∈ R ↔ e ∈ R')

lemma identV_iff (F : Set (Finset E)) (T : Finset E) :
    IsIdentifying (D.XvalidPath s t F) T ↔ IdentV D s t F T := by
  constructor
  · intro h P Q hP hQ hne
    obtain ⟨e, he, hx⟩ := h _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ (fun h' => hne (IC411.indicator_inj h'))
    exact ⟨e, he, (IC411.indicator_ne_iff P Q e).1 hx⟩
  · rintro h _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ hne
    obtain ⟨e, he, hx⟩ := h P Q hP hQ (fun h' => hne (by rw [h']))
    exact ⟨e, he, (IC411.indicator_ne_iff P Q e).2 hx⟩

lemma valid_iff (hst : s ≠ t) (R : Finset E) :
    D.IsValidPath s t (Fp a b) R ↔ ICT.Loc D s t R ∧ ∀ j, ¬ (a j ∈ R ∧ b j ∈ R) := by
  unfold Digraph.IsValidPath
  rw [ICT.isPath_iff_loc D hst]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun j hj => h2 _ ⟨j, rfl⟩ ?_⟩
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hj.1
    · exact hj.2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro f ⟨j, rfl⟩ hf
    exact h2 j ⟨hf (by simp), hf (by simp)⟩

/-- the standard configurations of a valid path -/
def stdC (R : Finset E) : Fin r → Bool := fun j => decide (b j ∈ R)

lemma stdC_compat {R : Finset E} (hv : ∀ j, ¬ (a j ∈ R ∧ b j ∈ R)) :
    ∀ j p, pa a b j p ∈ R → stdC b R j = p := by
  intro j p h
  cases p
  · simp only [pa_false] at h
    simp only [stdC, decide_eq_false_iff_not]
    exact fun hb => hv j ⟨h, hb⟩
  · simp only [pa_true] at h
    simp [stdC, h]

lemma lift0_mem_PS {c : Fin r → Bool} {R : Finset E} {e : E} :
    lift0 a b e ∈ PS a b c R ↔ e ∈ R := by
  rw [mem_PS]
  unfold lift0
  cases hd : dec a b e with
  | none => simp [inPS, dec_none a b hd]
  | some jp => obtain ⟨j, p⟩ := jp; simp [inPS, dec_spec a b hd]

lemma PS_inj {c : Fin r → Bool} {R R' : Finset E} (h : PS a b c R = PS a b c R') : R = R' := by
  ext e
  have h1 := lift0_mem_PS a b (c := c) (R := R) (e := e)
  have h2 := lift0_mem_PS a b (c := c) (R := R') (e := e)
  rw [h] at h1
  exact h1.symm.trans h2

variable (hst : s ≠ t) (hinj : ∀ j p j' p', pa a b j p = pa a b j' p' → j = j' ∧ p = p')
include hst hinj

/-- the projection of an arc of `D'` to `D` -/
def proj : A4 E r → Option E
  | .old e => some e
  | .sb0 j p => some (pa a b j p)
  | .sb1 j p => some (pa a b j p)
  | .sb2 j p => some (pa a b j p)
  | _ => none

/-- lifting an arc of `D` to the arc of `D'` carrying it -/
noncomputable def liftS (e : E) : A4 E r :=
  match dec a b e with | some (j, p) => .sb1 j p | none => .old e

/-- **Theorem C.4** (the reduction): the completion instance is a yes-instance iff the
forbidden-pairs identification instance is. -/
theorem c4_iff (Ebar : Finset E) (hbE : ∀ j, b j ∈ Ebar) (k : ℕ) :
    (∃ S' : Finset (A4 E r), S'.card ≤ k ∧
      IsIdentifying ((D4 D s t a b).Xpath .src .snk) (S' ∪ Eb4 a b Ebar)) ↔
    (∃ S : Finset E, S.card ≤ k ∧ IsIdentifying (D.XvalidPath s t (Fp a b)) (S ∪ Ebar)) := by
  have hsnk : (N4.src : N4 V r) ≠ N4.snk := by simp
  constructor
  · rintro ⟨S', hS', hid⟩
    rw [IC411.ident_iff] at hid
    refine ⟨S'.biUnion (fun x => (proj a b x).toFinset), ?_, ?_⟩
    · refine le_trans Finset.card_biUnion_le (le_trans ?_ hS')
      calc ∑ x ∈ S', ((proj a b x).toFinset).card ≤ ∑ _x ∈ S', 1 :=
            Finset.sum_le_sum (fun x _ => by cases proj a b x <;> simp)
        _ = S'.card := by simp
    rw [identV_iff]
    intro R R' hR hR' hne
    rw [valid_iff D s t a b hst] at hR hR'
    by_contra hagree
    push Not at hagree
    -- the configurations agree because `e'_j ∈ Ē`
    have hb : ∀ j, (b j ∈ R ↔ b j ∈ R') := fun j => hagree (b j) (Finset.mem_union_right _ (hbE j))
    have hcR := stdC_compat a b hR.2
    have hcR' : ∀ j p, pa a b j p ∈ R' → stdC b R j = p := by
      intro j p h
      have := stdC_compat a b hR'.2 j p h
      simpa [stdC, hb j] using this
    have hP := loc_PS D s t a b hinj R (stdC b R) hR.1 hcR
    have hQ := loc_PS D s t a b hinj R' (stdC b R) hR'.1 hcR'
    obtain ⟨x, hx, hxd⟩ := hid _ _ ((ICT.isPath_iff_loc _ hsnk).2 hP)
      ((ICT.isPath_iff_loc _ hsnk).2 hQ) (fun h => hne (PS_inj a b h))
    apply hxd
    rw [mem_PS, mem_PS]
    have key : ∀ e, (e ∈ Ebar ∨ ∃ y ∈ S', proj a b y = some e) → (e ∈ R ↔ e ∈ R') := by
      intro e he
      apply hagree
      rcases he with he | ⟨y, hy, hye⟩
      · exact Finset.mem_union_right _ he
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨y, hy, by simp [hye]⟩)
    have hxS : x ∈ S' ∨ inEb a b Ebar x = true := by
      rcases Finset.mem_union.1 hx with h | h
      · exact Or.inl h
      · exact Or.inr (by simpa [Eb4] using h)
    cases x with
    | old e =>
      simp only [inPS]
      have : e ∈ R ↔ e ∈ R' := key e (by
        rcases hxS with h | h
        · exact Or.inr ⟨_, h, rfl⟩
        · simp [inEb] at h; exact Or.inl h.1)
      rw [this]
    | gd j q => simp [inPS]
    | sb0 j p =>
      simp only [inPS]
      exact key _ (by
        rcases hxS with h | h
        · exact Or.inr ⟨_, h, rfl⟩
        · simp [inEb] at h; exact Or.inl h)
    | sb1 j p =>
      simp only [inPS]
      exact key _ (by
        rcases hxS with h | h
        · exact Or.inr ⟨_, h, rfl⟩
        · simp [inEb] at h; exact Or.inl h)
    | sb2 j p =>
      simp only [inPS]
      exact key _ (by
        rcases hxS with h | h
        · exact Or.inr ⟨_, h, rfl⟩
        · simp [inEb] at h; exact Or.inl h)
    | fc i => simp [inPS]
    | bc i => simp [inPS]
  · rintro ⟨S, hS, hid⟩
    rw [identV_iff] at hid
    refine ⟨S.image (liftS a b), le_trans Finset.card_image_le hS, ?_⟩
    rw [IC411.ident_iff]
    intro P Q hP hQ hne
    rw [ICT.isPath_iff_loc _ hsnk] at hP hQ
    by_contra hagree
    push Not at hagree
    have hE : ∀ x, inEb a b Ebar x = true → (x ∈ P ↔ x ∈ Q) :=
      fun x hx => hagree x (Finset.mem_union_right _ (by simp [Eb4, hx]))
    have hfc : ∀ i, (.fc i ∈ P ↔ .fc i ∈ Q) := fun i => hE _ rfl
    have hgd : ∀ j q, (.gd j q ∈ P ↔ .gd j q ∈ Q) := fun j q => hE _ rfl
    -- membership of the lifted arcs
    have hlift : ∀ {c : Fin r → Bool} {R : Finset E} (e : E),
        liftS a b e ∈ PS a b c R ↔ e ∈ R := by
      intro c R e
      rw [mem_PS]; unfold liftS
      cases hd : dec a b e with
      | none => simp [inPS, dec_none a b hd]
      | some jp => obtain ⟨j, p⟩ := jp; simp [inPS, dec_spec a b hd]
    have hliftE : ∀ e, e ∈ S ∪ Ebar → liftS a b e ∈ S.image (liftS a b) ∪ Eb4 a b Ebar := by
      intro e he
      rcases Finset.mem_union.1 he with h | h
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)
      · apply Finset.mem_union_right
        simp only [Eb4, Finset.mem_filter, Finset.mem_univ, true_and]
        unfold liftS
        cases hd : dec a b e with
        | none => simp [inEb, h, dec_none a b hd]
        | some jp => obtain ⟨j, p⟩ := jp; simp [inEb, dec_spec a b hd, h]
    apply hne
    rcases classify hst hinj hP with ⟨c, R, hR, hc, rfl⟩ | ⟨i, c, p, ℓ, rfl⟩ <;>
      rcases classify hst hinj hQ with ⟨c', R', hR', hc', rfl⟩ | ⟨i', c', p', ℓ', rfl⟩
    · -- both proper
      have hcc : c = c' := by
        funext j
        have := hgd j .sU3
        simp only [mem_PS, inPS] at this
        cases hcj : c j <;> cases hcj' : c' j <;> simp_all [Ga.cfg]
      subst hcc
      by_contra hPQ
      have hRR : R ≠ R' := fun h => hPQ (by rw [h])
      have hvR : D.IsValidPath s t (Fp a b) R := (valid_iff D s t a b hst R).2 ⟨hR, fun j hj => by
        have h1 := hc j false hj.1; have h2 := hc j true hj.2; rw [h1] at h2; cases h2⟩
      have hvR' : D.IsValidPath s t (Fp a b) R' := (valid_iff D s t a b hst R').2 ⟨hR', fun j hj => by
        have h1 := hc' j false hj.1; have h2 := hc' j true hj.2; rw [h1] at h2; cases h2⟩
      obtain ⟨e, he, hed⟩ := hid R R' hvR hvR' hRR
      apply hed
      rw [← hlift (c := c), ← hlift (c := c)]
      exact hagree _ (hliftE e he)
    · exfalso
      have := (hfc (Fin.last r)).1 (by simp [mem_PS, inPS])
      simp [mem_NP, inNP] at this; omega
    · exfalso
      have := (hfc (Fin.last r)).2 (by simp [mem_PS, inPS])
      simp [mem_NP, inNP] at this; omega
    · -- both non-proper
      have hii : i = i' := by
        have h1 := (hfc i.castSucc).1 (by rw [mem_NP]; simp [inNP])
        rw [mem_NP] at h1; simp only [inNP, Fin.val_castSucc] at h1
        have h2 := (hfc i'.castSucc).2 (by rw [mem_NP]; simp [inNP])
        rw [mem_NP] at h2; simp only [inNP, Fin.val_castSucc] at h2
        exact Fin.ext (by omega)
      subst hii
      apply ICT.loc_sub_eq _ hP hQ
      intro x hx
      by_cases hxE : inEb a b Ebar x = true
      · exact (hE x hxE).1 hx
      cases x with
      | sb1 j p0 =>
        rw [mem_NP] at hx
        obtain ⟨rfl, hℓ, rfl⟩ := hx
        subst hℓ
        have h1 : A4.gd (E := E) j (if p then .u3'U1 else .u3U1') ∈ NP j c p true := by
          rw [mem_NP]; exact Or.inr ⟨rfl, dir_long_mem p⟩
        have h2 := (hgd _ _).1 h1
        rw [mem_NP] at h2
        rcases h2 with ⟨h2, _⟩ | ⟨_, h2⟩
        · exact absurd h2 (lt_irrefl _)
        obtain ⟨rfl, rfl⟩ := dir_long p p' ℓ' h2
        rw [mem_NP]; exact ⟨rfl, rfl, rfl⟩
      | old e => rw [mem_NP] at hx; exact hx.elim
      | sb0 j p0 => rw [mem_NP] at hx; exact hx.elim
      | sb2 j p0 => rw [mem_NP] at hx; exact hx.elim
      | gd j q => exact absurd rfl hxE
      | fc i0 => exact absurd rfl hxE
      | bc i0 => exact absurd rfl hxE

/-- **Theorem C.4** (restriction): every arc of `Ē'` lies on an `s'`-`t'`-path. -/
theorem c4_restr (Ebar : Finset E)
    (hall : ∀ e, ∃ R, D.IsValidPath s t (Fp a b) R ∧ e ∈ R) (hex : ∃ R, D.IsValidPath s t (Fp a b) R) :
    ∀ x ∈ Eb4 a b Ebar, ∃ P, (D4 D s t a b).IsPath .src .snk P ∧ x ∈ P := by
  have hsnk : (N4.src : N4 V r) ≠ N4.snk := by simp
  -- a proper path through a valid `R` with configurations `c`
  have mk : ∀ R c, D.IsValidPath s t (Fp a b) R → (∀ j p, pa a b j p ∈ R → c j = p) →
      (D4 D s t a b).IsPath .src .snk (PS a b c R) := by
    intro R c hR hc
    rw [valid_iff D s t a b hst] at hR
    exact (ICT.isPath_iff_loc _ hsnk).2 (loc_PS D s t a b hinj R c hR.1 hc)
  have std : ∀ R, D.IsValidPath s t (Fp a b) R → (D4 D s t a b).IsPath .src .snk (PS a b (stdC b R) R) := by
    intro R hR
    exact mk R _ hR (stdC_compat a b ((valid_iff D s t a b hst R).1 hR).2)
  intro x hx
  simp only [Eb4, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  cases x with
  | old e =>
    simp [inEb] at hx
    obtain ⟨R, hR, he⟩ := hall e
    exact ⟨_, std R hR, by simp [mem_PS, inPS, he, hx.2]⟩
  | sb0 j p =>
    obtain ⟨R, hR, he⟩ := hall (pa a b j p)
    exact ⟨_, std R hR, by simp [mem_PS, inPS, he]⟩
  | sb1 j p =>
    obtain ⟨R, hR, he⟩ := hall (pa a b j p)
    exact ⟨_, std R hR, by simp [mem_PS, inPS, he]⟩
  | sb2 j p =>
    obtain ⟨R, hR, he⟩ := hall (pa a b j p)
    exact ⟨_, std R hR, by simp [mem_PS, inPS, he]⟩
  | fc i =>
    obtain ⟨R, hR⟩ := hex
    exact ⟨_, std R hR, by simp [mem_PS, inPS]⟩
  | bc i =>
    obtain ⟨R, hR⟩ := hex
    exact ⟨_, std R hR, by simp [mem_PS, inPS]⟩
  | gd j q =>
    obtain ⟨bb, hbb⟩ : ∃ bb, Ga.cfg bb q = true := by
      rcases cfg_cover q with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    obtain ⟨R, hR, he⟩ := hall (pa a b j bb)
    have hv := ((valid_iff D s t a b hst R).1 hR).2
    let c : Fin r → Bool := fun j' => if j' = j then bb else stdC b R j'
    have hc : ∀ j' p, pa a b j' p ∈ R → c j' = p := by
      intro j' p h
      by_cases hj : j' = j
      · subst hj
        simp only [c, if_true]
        by_contra hne
        have : p = !bb := by cases p <;> cases bb <;> simp_all
        subst this
        cases bb
        · exact hv j' ⟨he, h⟩
        · exact hv j' ⟨h, he⟩
      · simp only [c, hj, if_false]; exact stdC_compat a b hv j' p h
    exact ⟨_, mk R c hR hc, by simp [mem_PS, inPS, c, hbb]⟩

end ident

end IC4

end


open IdentifyControl IdentifyControl.SwitchGadget in
theorem solution {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (D : Digraph V E) (s t : V) {r : ℕ} (a b : Fin r → E) (Ebar : Finset E) (k : ℕ)
    (hst : s ≠ t) (hinj : ∀ j p j' p', pa a b j p = pa a b j' p' → j = j' ∧ p = p')
    (hbE : ∀ j, b j ∈ Ebar) :
    ((∃ S' : Finset (A4 E r), S'.card ≤ k ∧
        IsIdentifying ((D4 D s t a b).Xpath .src .snk) (S' ∪ Eb4 a b Ebar)) ↔
      (∃ S : Finset E, S.card ≤ k ∧ IsIdentifying (D.XvalidPath s t (Fp a b)) (S ∪ Ebar))) ∧
    ((∀ e, ∃ R, D.IsValidPath s t (Fp a b) R ∧ e ∈ R) → (∃ R, D.IsValidPath s t (Fp a b) R) →
      ∀ x ∈ Eb4 a b Ebar, ∃ P, (D4 D s t a b).IsPath .src .snk P ∧ x ∈ P) :=
  ⟨IC4.c4_iff D s t a b hst hinj Ebar hbE k, fun hall hex => IC4.c4_restr D s t a b hst hinj Ebar hall hex⟩
