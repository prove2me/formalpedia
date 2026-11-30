-- Prove2me | solution 1 for RhoMin.endp
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-11-28T12:53:17.353298+00:00
-- url     : https://prove2.me/submissions/18869b4d-6984-4229-856a-056335fc6b94

import Definitions.hex_a7.hex_e6.Def_RhoMin_Defs
import Definitions.hex_c0.hex_57.Def_RhoMin_Dir
import Definitions.hex_94.hex_b5.Def_RhoMin_Piece
import Definitions.hex_e2.hex_48.Def_RhoMin_Orient
import Definitions.hex_32.hex_1e.Def_RhoMin_Gadget
import Definitions.hex_e4.hex_fe.Def_RhoMin_Every
import Definitions.hex_a5.hex_cc.Def_RhoMin_Split
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count

namespace RhoMin

variable {V : Type*} [DecidableEq V]

set_option linter.unusedSectionVars false

variable {A : V → V → Prop}

theorem walk_cons_iff (x : V) (l : List V) :
    Walk A (x :: l) ↔ Walk A l ∧ ∀ y ∈ l.head?, A x y := by
  cases l with
  | nil => simp [Walk]
  | cons y l => simp [Walk, and_comm]

theorem walk_append : ∀ (l₁ l₂ : List V), Walk A (l₁ ++ l₂) ↔
    Walk A l₁ ∧ Walk A l₂ ∧ ∀ x ∈ l₁.getLast?, ∀ y ∈ l₂.head?, A x y
  | [], l₂ => by simp [Walk]
  | [x], l₂ => by
    rw [List.singleton_append, walk_cons_iff]; simp [Walk]
  | x :: y :: l, l₂ => by
    have ih := walk_append (y :: l) l₂
    show (A x y ∧ Walk A ((y :: l) ++ l₂)) ↔ (A x y ∧ Walk A (y :: l)) ∧ Walk A l₂ ∧
      ∀ a ∈ (x :: y :: l).getLast?, ∀ b ∈ l₂.head?, A a b
    rw [ih, List.getLast?_cons_cons]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h1, h2, h3, h4⟩

theorem Walk.left {l₁ l₂ : List V} (h : Walk A (l₁ ++ l₂)) : Walk A l₁ := ((walk_append _ _).1 h).1
theorem Walk.right {l₁ l₂ : List V} (h : Walk A (l₁ ++ l₂)) : Walk A l₂ :=
  ((walk_append _ _).1 h).2.1

/-- The arc into the vertex after `s`. -/
theorem Walk.junc_left {s t : List V} {p : V} (h : Walk A (s ++ p :: t)) (hs : s ≠ []) :
    A (s.getLast hs) p := by
  have := ((walk_append _ _).1 h).2.2 (s.getLast hs) (by simp [List.getLast?_eq_some_getLast hs]) p (by simp)
  exact this

/-- The arc out of the vertex before `t`. -/
theorem Walk.junc_right {t : List V} {p : V} (h : Walk A (p :: t)) (ht : t ≠ []) :
    A p (t.head ht) := by
  rw [walk_cons_iff] at h
  exact h.2 _ (by simp [List.head?_eq_some_head ht])

/-- A walk avoiding the ports `T` stays inside `S` or outside `S`. -/
theorem allin_or_allout (X S T : Finset V)
    (hS : ∀ u v, u ∈ X → v ∈ X → A u v → u ∉ T → v ∉ T → (u ∈ S ↔ v ∈ S)) :
    ∀ l : List V, Walk A l → (∀ x ∈ l, x ∈ X) → (∀ x ∈ l, x ∉ T) →
      (∀ x ∈ l, x ∈ S) ∨ (∀ x ∈ l, x ∉ S)
  | [], _, _, _ => Or.inl (by simp)
  | [x], _, _, _ => by by_cases h : x ∈ S <;> simp [h]
  | x :: y :: l, hw, hX, hT => by
    have hw' : Walk A (y :: l) := hw.2
    have ih := allin_or_allout X S T hS (y :: l) hw' (fun z hz => hX z (by simp [hz]))
      (fun z hz => hT z (by simp [hz]))
    have hxy := hS x y (hX x (by simp)) (hX y (by simp)) hw.1 (hT x (by simp)) (hT y (by simp))
    rcases ih with ih | ih
    · left; intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hxy.2 (ih y (by simp))
      · exact ih z hz
    · right; intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact fun h => ih y (by simp) (hxy.1 h)
      · exact ih z hz

/-- A list without repetitions, split at two distinct vertices. -/
theorem split2 (l : List V) (p q : V) (hpq : p ≠ q) :
    (p ∉ l ∧ q ∉ l) ∨ (∃ s t, l = s ++ p :: t ∧ q ∉ l) ∨ (∃ s t, l = s ++ q :: t ∧ p ∉ l) ∨
      (∃ s m t, l = s ++ p :: (m ++ q :: t)) ∨ (∃ s m t, l = s ++ q :: (m ++ p :: t)) := by
  by_cases hp : p ∈ l <;> by_cases hq : q ∈ l
  · obtain ⟨s, t, rfl⟩ := List.append_of_mem hp
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨s1, m, rfl⟩ := List.append_of_mem hq
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨s1, m, t, by simp⟩)))
    · rcases List.mem_cons.1 hq with hq | hq
      · exact absurd hq.symm hpq
      · obtain ⟨m, t1, rfl⟩ := List.append_of_mem hq
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, m, t1, rfl⟩)))
  · obtain ⟨s, t, rfl⟩ := List.append_of_mem hp
    exact Or.inr (Or.inl ⟨s, t, rfl, hq⟩)
  · obtain ⟨s, t, rfl⟩ := List.append_of_mem hq
    exact Or.inr (Or.inr (Or.inl ⟨s, t, rfl, hp⟩))
  · exact Or.inl ⟨hp, hq⟩

/-- In a list without repetitions, a nonempty list whose first and last elements agree has length 1. -/
theorem length_one_of_head_eq_last {l : List V} (hnd : l.Nodup) (hl : l ≠ [])
    (h : l.head hl = l.getLast hl) : l.length = 1 := by
  rcases l with _ | ⟨x, _ | ⟨y, r⟩⟩
  · exact absurd rfl hl
  · rfl
  · exfalso
    simp only [List.head_cons, List.getLast_cons_cons] at h
    have hmem : (y :: r).getLast (List.cons_ne_nil _ _) ∈ y :: r := List.getLast_mem _
    rw [← h] at hmem
    exact (List.nodup_cons.1 hnd).1 hmem

theorem cnt_append (S : Finset V) (l₁ l₂ : List V) : cnt S (l₁ ++ l₂) = cnt S l₁ + cnt S l₂ := by
  simp [cnt, List.countP_append]

theorem cnt_cons (S : Finset V) (x : V) (l : List V) :
    cnt S (x :: l) = cnt S l + if x ∈ S then 1 else 0 := by
  simp [cnt, List.countP_cons]

theorem cnt_le_length (S : Finset V) (l : List V) : cnt S l ≤ l.length := List.countP_le_length

theorem cnt_eq_zero {S : Finset V} {l : List V} (h : ∀ x ∈ l, x ∉ S) : cnt S l = 0 := by
  simp only [cnt, List.countP_eq_zero, decide_eq_true_eq]; exact h
end RhoMin

namespace RhoMin

variable {A : ℕ → ℕ → Prop}

theorem isEnd_head (s r : List ℕ) (hs : s ≠ []) : IsEnd (s.head hs) (s ++ r) := by
  left; cases s with
  | nil => exact absurd rfl hs
  | cons x s => simp

theorem isEnd_last (r t : List ℕ) (ht : t ≠ []) : IsEnd (t.getLast ht) (r ++ t) := by
  right; rw [List.getLast?_append, List.getLast?_eq_some_getLast ht]; simp

/-- Everything about `Q = s ++ p :: t`. -/
theorem decomp1 {Q s t : List ℕ} {p : ℕ} (hQ : Q = s ++ p :: t) (hnd : Q.Nodup) (hw : Walk A Q) :
    Walk A s ∧ Walk A t ∧ s.Nodup ∧ t.Nodup ∧ p ∉ s ∧ p ∉ t ∧ (∀ x ∈ s, x ∉ t) ∧
    (∀ hs : s ≠ [], A (s.getLast hs) p) ∧ (∀ ht : t ≠ [], A p (t.head ht)) ∧
    (∀ hs : s ≠ [], IsEnd (s.head hs) Q) ∧ (∀ ht : t ≠ [], IsEnd (t.getLast ht) Q) := by
  subst hQ
  have hpt : Walk A (p :: t) := hw.right
  refine ⟨hw.left, (walk_cons_iff p t).1 hpt |>.1, by grind, by grind, by grind, by grind, by grind,
    fun hs => hw.junc_left hs, fun ht => hpt.junc_right ht, fun hs => isEnd_head s _ hs,
    fun ht => ?_⟩
  have := isEnd_last (s ++ [p]) t ht
  simpa using this

/-- Everything about `Q = s ++ p :: (m ++ q :: t)`. -/
theorem decomp2 {Q s m t : List ℕ} {p q : ℕ} (hQ : Q = s ++ p :: (m ++ q :: t)) (hnd : Q.Nodup)
    (hw : Walk A Q) :
    Walk A s ∧ Walk A m ∧ Walk A t ∧ s.Nodup ∧ m.Nodup ∧ t.Nodup ∧
    p ∉ s ∧ p ∉ m ∧ p ∉ t ∧ q ∉ s ∧ q ∉ m ∧ q ∉ t ∧ (∀ x ∈ s, x ∉ t) ∧
    (∀ hs : s ≠ [], A (s.getLast hs) p) ∧ (∀ hm : m ≠ [], A p (m.head hm)) ∧
    (∀ hm : m ≠ [], A (m.getLast hm) q) ∧ (∀ ht : t ≠ [], A q (t.head ht)) ∧
    (∀ hs : s ≠ [], IsEnd (s.head hs) Q) ∧ (∀ ht : t ≠ [], IsEnd (t.getLast ht) Q) := by
  subst hQ
  have h1 : Walk A (p :: (m ++ q :: t)) := hw.right
  have h2 : Walk A (m ++ q :: t) := ((walk_cons_iff _ _).1 h1).1
  have h3 : Walk A (q :: t) := h2.right
  refine ⟨hw.left, h2.left, ((walk_cons_iff _ _).1 h3).1, by grind, by grind, by grind, by grind,
    by grind, by grind, by grind, by grind, by grind, by grind,
    fun hs => hw.junc_left hs, fun hm => ?_, fun hm => h2.junc_left hm, fun ht => h3.junc_right ht,
    fun hs => isEnd_head s _ hs, fun ht => ?_⟩
  · have := h1.junc_right (t := m ++ q :: t) (by simp)
    rwa [List.head_append_of_ne_nil hm] at this
  · have := isEnd_last (s ++ p :: m ++ [q]) t ht
    simpa using this

theorem not_mem_pair {x p q : ℕ} (h1 : x ≠ p) (h2 : x ≠ q) : x ∉ ({p, q} : Finset ℕ) := by
  simp [h1, h2]

variable {C : ChainData}

theorem portsI (hC : IsChain A C) {j : ℕ} (hj : j < C.K) :
    ∀ u v, u ∈ C.X → v ∈ C.X → A u v → u ∉ ({C.a j, C.b j} : Finset ℕ) →
      v ∉ ({C.a j, C.b j} : Finset ℕ) → (u ∈ C.I j ↔ v ∈ C.I j) := by
  intro u v hu hv huv hut hvt
  constructor
  · intro huI; by_contra hvI
    rcases hC.outI j hj u v hu hv huI hvI huv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at hvt
  · intro hvI; by_contra huI
    rcases hC.inI j hj u v hu hv huI hvI huv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp at hut

theorem head?_left (s r : List ℕ) (hs : s ≠ []) : (s ++ r).head? = some (s.head hs) := by
  cases s with
  | nil => exact absurd rfl hs
  | cons x s => simp

theorem getLast?_right (r t : List ℕ) (ht : t ≠ []) : (r ++ t).getLast? = some (t.getLast ht) := by
  rw [List.getLast?_append, List.getLast?_eq_some_getLast ht]; simp

theorem cnt_insert_le (a : ℕ) (S : Finset ℕ) :
    ∀ l : List ℕ, l.Nodup → cnt (insert a S) l ≤ cnt S l + (if a ∈ l then 1 else 0)
  | [], _ => by simp [cnt]
  | y :: l, hnd => by
    have ih := cnt_insert_le a S l (List.nodup_cons.1 hnd).2
    have hy := (List.nodup_cons.1 hnd).1
    rw [cnt_cons, cnt_cons]
    by_cases hya : y = a
    · subst hya
      have h0 : cnt (insert y S) l ≤ cnt S l := by simpa [hy] using ih
      simp only [Finset.mem_insert_self, List.mem_cons_self, ite_true]
      split_ifs <;> omega
    · have e1 : (y ∈ insert a S) ↔ y ∈ S := by simp [Finset.mem_insert, hya]
      have e2 : (a ∈ y :: l) ↔ a ∈ l := by simp [Ne.symm hya]
      simp only [e1, e2]
      split_ifs at ih ⊢ <;> omega

/-- A segment inside `I j` that is followed by a gate ends at a corner, so it has ≤ L vertices. -/
theorem left_seg_le (hC : IsChain A C) {j : ℕ} (hj : j < C.K) {L : ℕ}
    (hL : BoundL A (C.I j) (C.c j) (C.w j) L) {s : List ℕ} (hnd : s.Nodup) (hw : Walk A s)
    (hsX : ∀ x ∈ s, x ∈ C.X) (hsI : ∀ x ∈ s, x ∈ C.I j) (hs : s ≠ []) {g : ℕ} (hgX : g ∈ C.X)
    (hgI : g ∉ C.I j) (harc : A (s.getLast hs) g) : s.length ≤ L := by
  have hl := List.getLast?_eq_some_getLast hs
  rcases hC.outI j hj _ g (hsX _ (List.getLast_mem hs)) hgX (hsI _ (List.getLast_mem hs)) hgI harc
    with ⟨e, _⟩ | ⟨e, _⟩
  · exact hL s hnd hw hsI (Or.inl (Or.inr (by rw [hl, e])))
  · exact hL s hnd hw hsI (Or.inr (Or.inr (by rw [hl, e])))

/-- A segment inside `I j` that is preceded by a gate starts at a corner, so it has ≤ L vertices. -/
theorem right_seg_le (hC : IsChain A C) {j : ℕ} (hj : j < C.K) {L : ℕ}
    (hL : BoundL A (C.I j) (C.c j) (C.w j) L) {t : List ℕ} (hnd : t.Nodup) (hw : Walk A t)
    (htX : ∀ x ∈ t, x ∈ C.X) (htI : ∀ x ∈ t, x ∈ C.I j) (ht : t ≠ []) {g : ℕ} (hgX : g ∈ C.X)
    (hgI : g ∉ C.I j) (harc : A g (t.head ht)) : t.length ≤ L := by
  have hh := List.head?_eq_some_head ht
  rcases hC.inI j hj g _ hgX (htX _ (List.head_mem ht)) hgI (htI _ (List.head_mem ht)) harc
    with ⟨_, e⟩ | ⟨_, e⟩
  · exact hL t hnd hw htI (Or.inr (Or.inl (by rw [hh, e])))
  · exact hL t hnd hw htI (Or.inl (Or.inl (by rw [hh, e])))

/-- In or out: the count of a segment that avoids the gates. -/
theorem seg_cnt_le (hC : IsChain A C) {j : ℕ} (hj : j < C.K) {s : List ℕ} (hw : Walk A s)
    (hsX : ∀ x ∈ s, x ∈ C.X) (hsT : ∀ x ∈ s, x ∉ ({C.a j, C.b j} : Finset ℕ)) {B : ℕ}
    (hin : (∀ x ∈ s, x ∈ C.I j) → s ≠ [] → s.length ≤ B) :
    cnt (C.I j) s ≤ B ∧ (cnt (C.I j) s ≠ 0 → s ≠ [] ∧ ∀ x ∈ s, x ∈ C.I j) := by
  rcases allin_or_allout C.X (C.I j) {C.a j, C.b j} (portsI hC hj) s hw hsX hsT with h | h
  · by_cases hs : s = []
    · subst hs; simp [cnt]
    · exact ⟨(cnt_le_length _ _).trans (hin h hs), fun _ => ⟨hs, h⟩⟩
  · simp [cnt_eq_zero h]
end RhoMin

open RhoMin
variable {A : ℕ → ℕ → Prop}
variable {C : ChainData}

theorem solution (hC : IsChain A C) {j : ℕ} (hj : j < C.K) {L : ℕ}
    (hL : BoundL A (C.I j) (C.c j) (C.w j) L) {Q : List ℕ} (hnd : Q.Nodup) (hw : Walk A Q)
    (hX : ∀ x ∈ Q, x ∈ C.X)
    (hnot : ¬ ((∃ x ∈ Q.head?, x ∈ C.I j) ∧ (∃ y ∈ Q.getLast?, y ∈ C.I j))) :
    cnt (C.I j) Q ≤ L + 1 ∧ cnt (C.M j) Q ≤ L + 3 := by
  have hab := hC.ab j hj
  have haI := hC.aI j hj
  have hbI := hC.bI j hj
  have hI : cnt (C.I j) Q ≤ L + 1 := by
    rcases split2 Q (C.a j) (C.b j) hab with
      ⟨hp, hq⟩ | ⟨s, t, hQ, hq⟩ | ⟨s, t, hQ, hp⟩ | ⟨s, m, t, hQ⟩ | ⟨s, m, t, hQ⟩
    · have := seg_cnt_le hC hj (B := 0) hw hX
        (fun x hx => not_mem_pair (fun e => hp (e ▸ hx)) (fun e => hq (e ▸ hx))) (by
          intro hall hQ0; exfalso; apply hnot
          exact ⟨⟨_, List.head?_eq_some_head hQ0, hall _ (List.head_mem hQ0)⟩,
            ⟨_, List.getLast?_eq_some_getLast hQ0, hall _ (List.getLast_mem hQ0)⟩⟩)
      omega
    · obtain ⟨hws, hwt, hnds, hndt, hps, hpt, -, hjs, hjt, -, -⟩ := decomp1 hQ hnd hw
      subst hQ
      have hsX : ∀ x ∈ s, x ∈ C.X := fun x hx => hX x (by simp [hx])
      have htX : ∀ x ∈ t, x ∈ C.X := fun x hx => hX x (by simp [hx])
      have hgX : C.a j ∈ C.X := hX _ (by simp)
      have hs := seg_cnt_le hC hj (B := L) hws hsX
        (fun x hx => not_mem_pair (fun e => hps (e ▸ hx)) (fun e => hq (by simp [← e, hx]))) (fun hall hs0 => left_seg_le hC hj hL hnds hws hsX hall hs0 hgX haI (hjs hs0))
      have ht := seg_cnt_le hC hj (B := L) hwt htX
        (fun x hx => not_mem_pair (fun e => hpt (e ▸ hx)) (fun e => hq (by simp [← e, hx]))) (fun hall ht0 => right_seg_le hC hj hL hndt hwt htX hall ht0 hgX haI (hjt ht0))
      have hboth : ¬ (cnt (C.I j) s ≠ 0 ∧ cnt (C.I j) t ≠ 0) := by
        rintro ⟨h1, h2⟩
        obtain ⟨hs0, hsI⟩ := hs.2 h1
        obtain ⟨ht0, htI⟩ := ht.2 h2
        apply hnot
        refine ⟨⟨_, head?_left s _ hs0, hsI _ (List.head_mem hs0)⟩, ⟨_, ?_, htI _ (List.getLast_mem ht0)⟩⟩
        rw [show s ++ C.a j :: t = (s ++ [C.a j]) ++ t by simp]; exact getLast?_right _ t ht0
      simp only [cnt_append, cnt_cons, haI, ite_false, Nat.add_zero]
      omega
    · obtain ⟨hws, hwt, hnds, hndt, hps, hpt, -, hjs, hjt, -, -⟩ := decomp1 hQ hnd hw
      subst hQ
      have hsX : ∀ x ∈ s, x ∈ C.X := fun x hx => hX x (by simp [hx])
      have htX : ∀ x ∈ t, x ∈ C.X := fun x hx => hX x (by simp [hx])
      have hgX : C.b j ∈ C.X := hX _ (by simp)
      have hs := seg_cnt_le hC hj (B := L) hws hsX
        (fun x hx => not_mem_pair (fun e => hp (by simp [← e, hx])) (fun e => hps (e ▸ hx))) (fun hall hs0 => left_seg_le hC hj hL hnds hws hsX hall hs0 hgX hbI (hjs hs0))
      have ht := seg_cnt_le hC hj (B := L) hwt htX
        (fun x hx => not_mem_pair (fun e => hp (by simp [← e, hx])) (fun e => hpt (e ▸ hx))) (fun hall ht0 => right_seg_le hC hj hL hndt hwt htX hall ht0 hgX hbI (hjt ht0))
      have hboth : ¬ (cnt (C.I j) s ≠ 0 ∧ cnt (C.I j) t ≠ 0) := by
        rintro ⟨h1, h2⟩
        obtain ⟨hs0, hsI⟩ := hs.2 h1
        obtain ⟨ht0, htI⟩ := ht.2 h2
        apply hnot
        refine ⟨⟨_, head?_left s _ hs0, hsI _ (List.head_mem hs0)⟩, ⟨_, ?_, htI _ (List.getLast_mem ht0)⟩⟩
        rw [show s ++ C.b j :: t = (s ++ [C.b j]) ++ t by simp]; exact getLast?_right _ t ht0
      simp only [cnt_append, cnt_cons, hbI, ite_false, Nat.add_zero]
      omega
    · obtain ⟨hws, hwm, hwt, hnds, hndm, hndt, hps, hpm, hpt, hqs, hqm, hqt, -, hjs, hin, hout, hjt,
        -, -⟩ := decomp2 hQ hnd hw
      subst hQ
      have hsX : ∀ x ∈ s, x ∈ C.X := fun x hx => hX x (by simp [hx])
      have hmX : ∀ x ∈ m, x ∈ C.X := fun x hx => hX x (by simp [hx])
      have htX : ∀ x ∈ t, x ∈ C.X := fun x hx => hX x (by simp [hx])
      have hgX : C.a j ∈ C.X := hX _ (by simp)
      have hg'X : C.b j ∈ C.X := hX _ (by simp)
      have hs := seg_cnt_le hC hj (B := L) hws hsX
        (fun x hx => not_mem_pair (fun e => hps (e ▸ hx)) (fun e => hqs (e ▸ hx))) (fun hall hs0 => left_seg_le hC hj hL hnds hws hsX hall hs0 hgX haI (hjs hs0))
      have ht := seg_cnt_le hC hj (B := L) hwt htX
        (fun x hx => not_mem_pair (fun e => hpt (e ▸ hx)) (fun e => hqt (e ▸ hx))) (fun hall ht0 => right_seg_le hC hj hL hndt hwt htX hall ht0 hg'X hbI (hjt ht0))
      have hm := seg_cnt_le hC hj (B := 1) hwm hmX (fun x hx => not_mem_pair (fun e => hpm (e ▸ hx)) (fun e => hqm (e ▸ hx))) (by
        intro hall hm0
        have e1 := hC.inI j hj _ _ hgX (hmX _ (List.head_mem hm0)) haI (hall _ (List.head_mem hm0))
          (hin hm0)
        have e2 := hC.outI j hj _ _ (hmX _ (List.getLast_mem hm0)) hg'X (hall _ (List.getLast_mem hm0))
          hbI (hout hm0)
        have hhl : m.head hm0 = m.getLast hm0 := by
          rcases e1 with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rcases e2 with ⟨e2, h2⟩ | ⟨e2, h2⟩
          all_goals first
            | (exfalso; exact hab h1) | (exfalso; exact hab h1.symm)
            | (exfalso; exact hab h2) | (exfalso; exact hab h2.symm) | (rw [e1, e2])
        exact (length_one_of_head_eq_last hndm hm0 hhl).le)
      have hboth : ¬ (cnt (C.I j) s ≠ 0 ∧ cnt (C.I j) t ≠ 0) := by
        rintro ⟨h1, h2⟩
        obtain ⟨hs0, hsI⟩ := hs.2 h1
        obtain ⟨ht0, htI⟩ := ht.2 h2
        apply hnot
        refine ⟨⟨_, head?_left s _ hs0, hsI _ (List.head_mem hs0)⟩, ⟨_, ?_, htI _ (List.getLast_mem ht0)⟩⟩
        rw [show s ++ C.a j :: (m ++ C.b j :: t) = (s ++ C.a j :: m ++ [C.b j]) ++ t by simp]
        exact getLast?_right _ t ht0
      simp only [cnt_append, cnt_cons, haI, hbI, ite_false, Nat.add_zero]
      omega
    · obtain ⟨hws, hwm, hwt, hnds, hndm, hndt, hps, hpm, hpt, hqs, hqm, hqt, -, hjs, hin, hout, hjt,
        -, -⟩ := decomp2 hQ hnd hw
      subst hQ
      have hsX : ∀ x ∈ s, x ∈ C.X := fun x hx => hX x (by simp [hx])
      have hmX : ∀ x ∈ m, x ∈ C.X := fun x hx => hX x (by simp [hx])
      have htX : ∀ x ∈ t, x ∈ C.X := fun x hx => hX x (by simp [hx])
      have hgX : C.b j ∈ C.X := hX _ (by simp)
      have hg'X : C.a j ∈ C.X := hX _ (by simp)
      have hs := seg_cnt_le hC hj (B := L) hws hsX
        (fun x hx => not_mem_pair (fun e => hqs (e ▸ hx)) (fun e => hps (e ▸ hx))) (fun hall hs0 => left_seg_le hC hj hL hnds hws hsX hall hs0 hgX hbI (hjs hs0))
      have ht := seg_cnt_le hC hj (B := L) hwt htX
        (fun x hx => not_mem_pair (fun e => hqt (e ▸ hx)) (fun e => hpt (e ▸ hx))) (fun hall ht0 => right_seg_le hC hj hL hndt hwt htX hall ht0 hg'X haI (hjt ht0))
      have hm := seg_cnt_le hC hj (B := 1) hwm hmX (fun x hx => not_mem_pair (fun e => hqm (e ▸ hx)) (fun e => hpm (e ▸ hx))) (by
        intro hall hm0
        have e1 := hC.inI j hj _ _ hgX (hmX _ (List.head_mem hm0)) hbI (hall _ (List.head_mem hm0))
          (hin hm0)
        have e2 := hC.outI j hj _ _ (hmX _ (List.getLast_mem hm0)) hg'X (hall _ (List.getLast_mem hm0))
          haI (hout hm0)
        have hhl : m.head hm0 = m.getLast hm0 := by
          rcases e1 with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rcases e2 with ⟨e2, h2⟩ | ⟨e2, h2⟩
          all_goals first
            | (exfalso; exact hab h1) | (exfalso; exact hab h1.symm)
            | (exfalso; exact hab h2) | (exfalso; exact hab h2.symm) | (rw [e1, e2])
        exact (length_one_of_head_eq_last hndm hm0 hhl).le)
      have hboth : ¬ (cnt (C.I j) s ≠ 0 ∧ cnt (C.I j) t ≠ 0) := by
        rintro ⟨h1, h2⟩
        obtain ⟨hs0, hsI⟩ := hs.2 h1
        obtain ⟨ht0, htI⟩ := ht.2 h2
        apply hnot
        refine ⟨⟨_, head?_left s _ hs0, hsI _ (List.head_mem hs0)⟩, ⟨_, ?_, htI _ (List.getLast_mem ht0)⟩⟩
        rw [show s ++ C.b j :: (m ++ C.a j :: t) = (s ++ C.b j :: m ++ [C.a j]) ++ t by simp]
        exact getLast?_right _ t ht0
      simp only [cnt_append, cnt_cons, haI, hbI, ite_false, Nat.add_zero]
      omega
  refine ⟨hI, ?_⟩
  have h1 := cnt_insert_le (C.a j) (insert (C.b j) (C.I j)) Q hnd
  have h2 := cnt_insert_le (C.b j) (C.I j) Q hnd
  unfold ChainData.M
  split_ifs at h1 h2 <;> omega
