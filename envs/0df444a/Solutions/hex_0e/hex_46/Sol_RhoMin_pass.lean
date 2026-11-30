-- Prove2me | solution 1 for RhoMin.pass
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-11-28T12:47:02.121516+00:00
-- url     : https://prove2.me/submissions/4ff1a84c-e5a1-44fc-8492-95ea25fd5d1a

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

theorem seg_out {X S T : Finset ℕ}
    (hS : ∀ u v, u ∈ X → v ∈ X → A u v → u ∉ T → v ∉ T → (u ∈ S ↔ v ∈ S))
    {s : List ℕ} (hw : Walk A s) (hX : ∀ x ∈ s, x ∈ X) (hT : ∀ x ∈ s, x ∉ T)
    (h : s = [] ∨ ∃ e ∈ s, e ∉ S) : ∀ x ∈ s, x ∉ S := by
  rcases allin_or_allout X S T hS s hw hX hT with h' | h'
  · rcases h with rfl | ⟨e, he, heS⟩
    · simp
    · exact absurd (h' e he) heS
  · exact h'

theorem seg_in {X S T : Finset ℕ}
    (hS : ∀ u v, u ∈ X → v ∈ X → A u v → u ∉ T → v ∉ T → (u ∈ S ↔ v ∈ S))
    {s : List ℕ} (hw : Walk A s) (hX : ∀ x ∈ s, x ∈ X) (hT : ∀ x ∈ s, x ∉ T)
    {e : ℕ} (he : e ∈ s) (heS : e ∈ S) : ∀ x ∈ s, x ∈ S := by
  rcases allin_or_allout X S T hS s hw hX hT with h' | h'
  · exact h'
  · exact absurd heS (h' e he)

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

theorem seg_out_end {X S T : Finset ℕ}
    (hS : ∀ u v, u ∈ X → v ∈ X → A u v → u ∉ T → v ∉ T → (u ∈ S ↔ v ∈ S))
    {Q s : List ℕ} (hw : Walk A s) (hX : ∀ x ∈ s, x ∈ X) (hT : ∀ x ∈ s, x ∉ T)
    (hend : ∀ x, IsEnd x Q → x ∉ S)
    (he : (∀ hs : s ≠ [], IsEnd (s.head hs) Q) ∨ (∀ hs : s ≠ [], IsEnd (s.getLast hs) Q)) :
    ∀ x ∈ s, x ∉ S := by
  refine seg_out hS hw hX hT ?_
  by_cases hs : s = []
  · exact Or.inl hs
  · rcases he with he | he
    · exact Or.inr ⟨_, List.head_mem hs, hend _ (he hs)⟩
    · exact Or.inr ⟨_, List.getLast_mem hs, hend _ (he hs)⟩

variable {C : ChainData}

theorem portsM (hC : IsChain A C) {j : ℕ} (hj : j < C.K) :
    ∀ u v, u ∈ C.X → v ∈ C.X → A u v → u ∉ ({C.z j, C.z (j + 1)} : Finset ℕ) →
      v ∉ ({C.z j, C.z (j + 1)} : Finset ℕ) → (u ∈ C.M j ↔ v ∈ C.M j) := by
  intro u v hu hv huv hut hvt
  constructor
  · intro huM; by_contra hvM
    rcases hC.outM j hj u v hu hv huM hvM huv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at hvt
  · intro hvM; by_contra huM
    rcases hC.inM j hj u v hu hv huM hvM huv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp at hut
end RhoMin

open RhoMin
variable {A : ℕ → ℕ → Prop}
variable {C : ChainData}

theorem solution (hC : IsChain A C) {j : ℕ} (hj : j < C.K) {Q : List ℕ} (hnd : Q.Nodup) (hw : Walk A Q)
    (hX : ∀ x ∈ Q, x ∈ C.X) (hend : ∀ x, IsEnd x Q → x ∉ C.M j) :
    cnt (C.M j) Q ≤ 1 ∧ (cnt (C.M j) Q ≠ 0 → C.z j ∈ Q ∧ C.z (j + 1) ∈ Q) := by
  have hpq : C.z j ≠ C.z (j + 1) := fun h => by
    have := hC.zne j (by omega) (j + 1) (by omega) h; omega
  have hpM : C.z j ∉ C.M j := hC.zM j (by omega) j hj
  have hqM : C.z (j + 1) ∉ C.M j := hC.zM (j + 1) (by omega) j hj
  have hS := portsM hC hj
  rcases split2 Q (C.z j) (C.z (j + 1)) hpq with
    ⟨hp, hq⟩ | ⟨s, t, hQ, hq⟩ | ⟨s, t, hQ, hp⟩ | ⟨s, m, t, hQ⟩ | ⟨s, m, t, hQ⟩
  · have hout := seg_out hS hw hX (fun x hx => not_mem_pair (fun e => hp (e ▸ hx))
      (fun e => hq (e ▸ hx))) (by
        cases Q with
        | nil => exact Or.inl rfl
        | cons x l => exact Or.inr ⟨x, by simp, hend x (Or.inl rfl)⟩)
    simp [cnt_eq_zero hout]
  · obtain ⟨hws, hwt, -, -, hps, hpt, -, -, -, hs, ht⟩ := decomp1 hQ hnd hw
    subst hQ
    have h1 := seg_out_end hS hws (fun x hx => hX x (by simp [hx]))
      (fun x hx => not_mem_pair (fun e => hps (e ▸ hx)) (fun e => hq (by simp [← e, hx]))) hend
      (Or.inl hs)
    have h2 := seg_out_end hS hwt (fun x hx => hX x (by simp [hx]))
      (fun x hx => not_mem_pair (fun e => hpt (e ▸ hx)) (fun e => hq (by simp [← e, hx]))) hend
      (Or.inr ht)
    simp [cnt_append, cnt_cons, cnt_eq_zero h1, cnt_eq_zero h2, hpM]
  · obtain ⟨hws, hwt, -, -, hps, hpt, -, -, -, hs, ht⟩ := decomp1 hQ hnd hw
    subst hQ
    have h1 := seg_out_end hS hws (fun x hx => hX x (by simp [hx]))
      (fun x hx => not_mem_pair (fun e => hp (by simp [← e, hx])) (fun e => hps (e ▸ hx))) hend
      (Or.inl hs)
    have h2 := seg_out_end hS hwt (fun x hx => hX x (by simp [hx]))
      (fun x hx => not_mem_pair (fun e => hp (by simp [← e, hx])) (fun e => hpt (e ▸ hx))) hend
      (Or.inr ht)
    simp [cnt_append, cnt_cons, cnt_eq_zero h1, cnt_eq_zero h2, hqM]
  · obtain ⟨hws, hwm, hwt, -, hndm, -, hps, hpm, hpt, hqs, hqm, hqt, -, -, hin, hout, -, hs, ht⟩ :=
      decomp2 hQ hnd hw
    subst hQ
    have h1 := seg_out_end hS hws (fun x hx => hX x (by simp [hx]))
      (fun x hx => not_mem_pair (fun e => hps (e ▸ hx)) (fun e => hqs (e ▸ hx))) hend (Or.inl hs)
    have h2 := seg_out_end hS hwt (fun x hx => hX x (by simp [hx]))
      (fun x hx => not_mem_pair (fun e => hpt (e ▸ hx)) (fun e => hqt (e ▸ hx))) hend (Or.inr ht)
    have hm : cnt (C.M j) m ≤ 1 := by
      by_cases hm0 : m = []
      · simp [hm0, cnt]
      by_cases hmo : ∀ x ∈ m, x ∉ C.M j
      · simp [cnt_eq_zero hmo]
      push Not at hmo
      obtain ⟨e, he, heM⟩ := hmo
      have hmX : ∀ x ∈ m, x ∈ C.X := fun x hx => hX x (by simp [hx])
      have hmT : ∀ x ∈ m, x ∉ ({C.z j, C.z (j + 1)} : Finset ℕ) :=
        fun x hx => not_mem_pair (fun e => hpm (e ▸ hx)) (fun e => hqm (e ▸ hx))
      have hall := seg_in hS hwm hmX hmT he heM
      have e1 := hC.inM j hj _ _ (hX _ (by simp)) (hmX _ (List.head_mem hm0)) hpM
        (hall _ (List.head_mem hm0)) (hin hm0)
      have e2 := hC.outM j hj _ _ (hmX _ (List.getLast_mem hm0)) (hX _ (by simp))
        (hall _ (List.getLast_mem hm0)) hqM (hout hm0)
      have hhl : m.head hm0 = m.getLast hm0 := by
        rcases e1 with ⟨_, e1⟩ | ⟨e1, _⟩
        · rcases e2 with ⟨e2, _⟩ | ⟨_, e2⟩
          · rw [e1, e2]
          · exact absurd e2.symm hpq
        · exact absurd e1 hpq
      have := length_one_of_head_eq_last hndm hm0 hhl
      exact (cnt_le_length _ _).trans this.le
    refine ⟨?_, fun _ => ⟨by simp, by simp⟩⟩
    simp only [cnt_append, cnt_cons, cnt_eq_zero h1, cnt_eq_zero h2, hpM, hqM, ite_false]
    omega
  · obtain ⟨hws, hwm, hwt, -, hndm, -, hps, hpm, hpt, hqs, hqm, hqt, -, -, hin, hout, -, hs, ht⟩ :=
      decomp2 hQ hnd hw
    subst hQ
    have h1 := seg_out_end hS hws (fun x hx => hX x (by simp [hx]))
      (fun x hx => not_mem_pair (fun e => hqs (e ▸ hx)) (fun e => hps (e ▸ hx))) hend (Or.inl hs)
    have h2 := seg_out_end hS hwt (fun x hx => hX x (by simp [hx]))
      (fun x hx => not_mem_pair (fun e => hqt (e ▸ hx)) (fun e => hpt (e ▸ hx))) hend (Or.inr ht)
    have hm : cnt (C.M j) m ≤ 1 := by
      by_cases hm0 : m = []
      · simp [hm0, cnt]
      by_cases hmo : ∀ x ∈ m, x ∉ C.M j
      · simp [cnt_eq_zero hmo]
      push Not at hmo
      obtain ⟨e, he, heM⟩ := hmo
      have hmX : ∀ x ∈ m, x ∈ C.X := fun x hx => hX x (by simp [hx])
      have hmT : ∀ x ∈ m, x ∉ ({C.z j, C.z (j + 1)} : Finset ℕ) :=
        fun x hx => not_mem_pair (fun e => hqm (e ▸ hx)) (fun e => hpm (e ▸ hx))
      have hall := seg_in hS hwm hmX hmT he heM
      have e1 := hC.inM j hj _ _ (hX _ (by simp)) (hmX _ (List.head_mem hm0)) hqM
        (hall _ (List.head_mem hm0)) (hin hm0)
      have e2 := hC.outM j hj _ _ (hmX _ (List.getLast_mem hm0)) (hX _ (by simp))
        (hall _ (List.getLast_mem hm0)) hpM (hout hm0)
      have hhl : m.head hm0 = m.getLast hm0 := by
        rcases e1 with ⟨e1, _⟩ | ⟨_, e1⟩
        · exact absurd e1.symm hpq
        · rcases e2 with ⟨_, e2⟩ | ⟨e2, _⟩
          · exact absurd e2 hpq
          · rw [e1, e2]
      have := length_one_of_head_eq_last hndm hm0 hhl
      exact (cnt_le_length _ _).trans this.le
    refine ⟨?_, fun _ => ⟨by simp, by simp⟩⟩
    simp only [cnt_append, cnt_cons, cnt_eq_zero h1, cnt_eq_zero h2, hpM, hqM, ite_false]
    omega
