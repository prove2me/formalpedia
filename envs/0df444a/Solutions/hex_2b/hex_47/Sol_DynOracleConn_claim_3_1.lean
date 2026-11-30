-- Prove2me | solution 1 for DynOracleConn.claim_3_1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:27:29.899288+00:00
-- url     : https://prove2.me/submissions/614eb5f5-99e9-4ffb-9920-08e11a2a02f9

-- Proved automatically by prove2me-at-weekly-reset (https://github.com/sattath/prove2me-at-weekly-reset), an unattended Claude Code agent.
import Mathlib
import Definitions.hex_62.hex_53.Def_DynOracleConn_Gadget

open DynOracleConn

/-- prefix parity of the first `j` switch bits -/
def pB {d : ℕ} (z : Fin d → Bool) (j : ℕ) : Bool :=
  decide (Odd ((Finset.univ.filter (fun k : Fin d => k.val < j ∧ z k = true)).card))

lemma pB_zero {d : ℕ} (z : Fin d → Bool) : pB z 0 = false := by
  simp [pB]

lemma pB_succ {d : ℕ} (z : Fin d → Bool) (j : Fin d) :
    pB z (j.val + 1) = xor (pB z j.val) (z j) := by
  unfold pB
  by_cases hz : z j = true
  · have : (Finset.univ.filter (fun k : Fin d => k.val < j.val + 1 ∧ z k = true)) =
        insert j (Finset.univ.filter (fun k : Fin d => k.val < j.val ∧ z k = true)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hk : k = j
        · left; exact hk
        · right; refine ⟨?_, h2⟩
          have : k.val ≠ j.val := fun h => hk (Fin.ext h)
          omega
      · rintro (h | ⟨h1, h2⟩)
        · subst h; exact ⟨by omega, hz⟩
        · exact ⟨by omega, h2⟩
    rw [this, Finset.card_insert_of_notMem (by simp)]
    rw [hz]
    rw [Bool.eq_iff_iff]
    simp [Nat.odd_add_one]
  · have hz' : z j = false := by simpa using hz
    have : (Finset.univ.filter (fun k : Fin d => k.val < j.val + 1 ∧ z k = true)) =
        (Finset.univ.filter (fun k : Fin d => k.val < j.val ∧ z k = true)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        have : k ≠ j := by rintro rfl; exact hz h2
        have : k.val ≠ j.val := fun h => this (Fin.ext h)
        omega
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    rw [this, hz']
    simp

lemma yval_eq_pB {d : ℕ} (X : PPHPInst d) (i : Fin d) :
    yval X i = pB X.2 ((X.1 i).val + 1) := by
  unfold yval parity pB
  rw [Finset.filter_filter]
  have : (Finset.univ.filter fun k : Fin d => k ≤ X.1 i ∧ X.2 k = true) =
      Finset.univ.filter (fun k : Fin d => k.val < (X.1 i).val + 1 ∧ X.2 k = true) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  rw [this]

/-- the "lies on path 0" predicate on named vertices -/
def onP {d : ℕ} (X : PPHPInst d) : GV d → Prop
  | GV.s => True
  | GV.t => False
  | GV.l b j => b = pB X.2 j.val
  | GV.r b j => b = pB X.2 (j.val + 1)
  | GV.u b i => b = pB X.2 ((X.1 i).val + 1)
  | GV.v b i => b = pB X.2 ((X.1 i).val + 1)

lemma edge_onP {d : ℕ} (X : PPHPInst d) (p : GV d × GV d) (hp : p ∈ gadgetEdges X) :
    (onP X p.1 ↔ onP X p.2) := by
  simp only [gadgetEdges, List.mem_append] at hp
  rcases hp with hp | hp
  · unfold fixedEdges at hp
    simp only [List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · split_ifs at hp with h
      · simp only [List.mem_singleton] at hp
        rw [hp]; simp [onP, pB_zero]
      · simp at hp
    · rw [List.mem_flatMap] at hp
      obtain ⟨j, -, hj⟩ := hp
      split_ifs at hj with h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl <;> simp [onP]
      · simp at hj
    · rw [List.mem_flatMap] at hp
      obtain ⟨j, -, hj⟩ := hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> simp [onP]
  · unfold variableEdges at hp
    rw [List.mem_flatMap] at hp
    obtain ⟨i, -, hi⟩ := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> simp only [onP, pB_succ] <;>
      generalize pB X.2 (X.1 i).val = a <;> generalize X.2 (X.1 i) = q <;>
      cases a <;> cases q <;> decide

lemma gadget_adj_of_mem {n d : ℕ} (e : GV d ↪ Fin n) (X : PPHPInst d) (p : GV d × GV d)
    (hp : p ∈ gadgetEdges X) (hne : p.1 ≠ p.2) : (gadget e X).Adj (e p.1) (e p.2) := by
  unfold gadget
  rw [SimpleGraph.fromEdgeSet_adj]
  exact ⟨⟨p, hp, rfl⟩, fun h => hne (e.injective h)⟩

lemma var_mem_lu {d : ℕ} (X : PPHPInst d) (i : Fin d) (b : Bool) :
    ((GV.l b (X.1 i) : GV d), GV.u (xor b (X.2 (X.1 i))) i) ∈ gadgetEdges X := by
  simp only [gadgetEdges, variableEdges, List.mem_append, List.mem_flatMap, List.mem_finRange,
    true_and]
  right; exact ⟨i, by cases b <;> simp⟩

lemma var_mem_vr {d : ℕ} (X : PPHPInst d) (i : Fin d) (b : Bool) :
    ((GV.v b i : GV d), GV.r b (X.1 i)) ∈ gadgetEdges X := by
  simp only [gadgetEdges, variableEdges, List.mem_append, List.mem_flatMap, List.mem_finRange,
    true_and]
  right; exact ⟨i, by cases b <;> simp⟩

lemma fix_mem_uv {d : ℕ} (X : PPHPInst d) (i : Fin d) (b : Bool) :
    ((GV.u b i : GV d), GV.v b i) ∈ gadgetEdges X := by
  simp only [gadgetEdges, fixedEdges, List.mem_append, List.mem_flatMap, List.mem_finRange,
    true_and]
  left; right; exact ⟨i, by cases b <;> simp⟩

lemma fix_mem_rl {d : ℕ} (X : PPHPInst d) (j : Fin d) (h : j.val + 1 < d) (b : Bool) :
    ((GV.r b j : GV d), GV.l b ⟨j.val + 1, h⟩) ∈ gadgetEdges X := by
  simp only [gadgetEdges, fixedEdges, List.mem_append, List.mem_flatMap, List.mem_finRange,
    true_and]
  left; left; right; refine ⟨j, ?_⟩
  rw [dif_pos h]
  cases b <;> simp

lemma reach_l {n d : ℕ} (e : GV d ↪ Fin n) (X : PPHPInst d) :
    ∀ (m : ℕ) (j : Fin d), j.val = m → (gadget e X).Reachable (e GV.s) (e (GV.l (pB X.2 j.val) j)) := by
  intro m
  induction m with
  | zero =>
    intro j hj
    have hd : 0 < d := by omega
    have hj' : j = ⟨0, hd⟩ := Fin.ext hj
    subst hj'
    simp only [pB_zero]
    apply SimpleGraph.Adj.reachable
    apply gadget_adj_of_mem e X ((GV.s : GV d), GV.l false ⟨0, hd⟩)
    · simp [gadgetEdges, fixedEdges, hd]
    · simp
  | succ m ih =>
    intro j hj
    have hm : m < d := by omega
    have h0 := ih ⟨m, hm⟩ rfl
    obtain ⟨i, hpi⟩ : ∃ i, X.1 i = ⟨m, hm⟩ := ⟨X.1.symm ⟨m, hm⟩, by simp⟩
    have hlt : m + 1 < d := by omega
    have hjj : j = ⟨m + 1, hlt⟩ := Fin.ext hj
    subst hjj
    have hc : pB X.2 (m + 1) = xor (pB X.2 m) (X.2 ⟨m, hm⟩) := pB_succ X.2 ⟨m, hm⟩
    have e1 := gadget_adj_of_mem e X _ (var_mem_lu X i (pB X.2 m)) (by simp)
    have e2 := gadget_adj_of_mem e X _ (fix_mem_uv X i (xor (pB X.2 m) (X.2 ⟨m, hm⟩))) (by simp)
    have e3 := gadget_adj_of_mem e X _ (var_mem_vr X i (xor (pB X.2 m) (X.2 ⟨m, hm⟩))) (by simp)
    have e4 := gadget_adj_of_mem e X _ (fix_mem_rl X ⟨m, hm⟩ hlt (xor (pB X.2 m) (X.2 ⟨m, hm⟩)))
      (by simp)
    simp only [hpi] at e1 e3
    show (gadget e X).Reachable (e GV.s) (e (GV.l (pB X.2 (m + 1)) ⟨m + 1, hlt⟩))
    rw [hc]
    exact h0.trans (e1.reachable.trans (e2.reachable.trans (e3.reachable.trans e4.reachable)))

lemma walk_inv {V : Type} (G : SimpleGraph V) (Q : V → Prop) (H : ∀ x y, G.Adj x y → Q x → Q y) :
    ∀ (a b : V) (w : G.Walk a b), Q a → Q b := by
  intro a b w
  induction w with
  | nil => exact id
  | cons h _ ih => exact fun hq => ih (H _ _ h hq)

theorem solution {n d : ℕ} (e : GV d ↪ Fin n) (X : PPHPInst d) (i : Fin d) :
    (gadget e X).Reachable (e GV.s) (e (GV.v false i)) ↔ yval X i = false := by
  rw [yval_eq_pB]
  constructor
  · rintro ⟨w⟩
    let Q : Fin n → Prop := fun x => ∃ g, e g = x ∧ onP X g
    have H : ∀ x y, (gadget e X).Adj x y → Q x → Q y := by
      intro x y hxy hx
      unfold gadget at hxy
      rw [SimpleGraph.fromEdgeSet_adj] at hxy
      obtain ⟨⟨p, hp, hpe⟩, -⟩ := hxy
      obtain ⟨g, rfl, hg⟩ := hx
      have hinv := edge_onP X p hp
      rcases Sym2.eq_iff.mp hpe with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨p.2, h2.symm, hinv.mp (by rw [← e.injective h1]; exact hg)⟩
      · exact ⟨p.1, h2.symm, hinv.mpr (by rw [← e.injective h1]; exact hg)⟩
    obtain ⟨g, hg, hpg⟩ := walk_inv _ Q H _ _ w ⟨GV.s, rfl, trivial⟩
    have := e.injective hg
    subst this
    simp only [onP] at hpg
    exact hpg.symm
  · intro hy
    have hy' : xor (pB X.2 (X.1 i).val) (X.2 (X.1 i)) = false := by rw [← pB_succ]; exact hy
    have h0 := reach_l e X _ (X.1 i) rfl
    have e1 := gadget_adj_of_mem e X _ (var_mem_lu X i (pB X.2 (X.1 i).val)) (by simp)
    rw [hy'] at e1
    have e2 := gadget_adj_of_mem e X _ (fix_mem_uv X i false) (by simp)
    exact h0.trans (e1.reachable.trans e2.reachable)
