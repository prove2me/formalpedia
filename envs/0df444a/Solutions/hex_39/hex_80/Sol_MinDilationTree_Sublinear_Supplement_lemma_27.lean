-- Prove2me | solution 1 for MinDilationTree.Sublinear.Supplement.lemma_27
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:59:20.402687+00:00
-- url     : https://prove2.me/submissions/91685a61-a240-4b62-b5c2-5ae94180e5f4

import Definitions.hex_1a.hex_52.Def_MinDilationTree_Sublinear_Supplement_Encoding

section
set_option autoImplicit false

namespace MinDilationTree.Sublinear.Dev.RAM

open MatMulTimeLP

/-! ### A small step calculus for the deterministic real RAM -/

noncomputable def nxt (A : Program) (s : State) : State := step A (fun _ => (0, 0)) 0 s

/-- From `s`, some state satisfying `Q` is reached in at most `k` steps. -/
def Reaches (A : Program) (k : ℕ) (s : State) (Q : State → Prop) : Prop :=
  ∃ j ≤ k, Q ((nxt A)^[j] s)

variable {A : Program}

theorem Reaches.done {k : ℕ} {s : State} {Q : State → Prop} (h : Q s) : Reaches A k s Q :=
  ⟨0, Nat.zero_le _, h⟩

theorem Reaches.mono {k k' : ℕ} {s : State} {Q : State → Prop} (h : Reaches A k s Q)
    (hk : k ≤ k') : Reaches A k' s Q := by
  obtain ⟨j, hj, hq⟩ := h
  exact ⟨j, le_trans hj hk, hq⟩

theorem Reaches.seq {k k1 k2 : ℕ} {s : State} {P Q : State → Prop} (h : Reaches A k1 s P)
    (h' : ∀ s', P s' → Reaches A k2 s' Q) (hk : k1 + k2 ≤ k) : Reaches A k s Q := by
  obtain ⟨j, hj, hp⟩ := h
  obtain ⟨j', hj', hq⟩ := h' _ hp
  refine ⟨j' + j, by omega, ?_⟩
  rw [Function.iterate_add_apply]
  exact hq

theorem Reaches.one {k : ℕ} {s s' : State} {Q : State → Prop} (h : nxt A s = s')
    (h' : Reaches A k s' Q) : Reaches A (k+1) s Q := by
  obtain ⟨j, hj, hq⟩ := h'
  refine ⟨j+1, by omega, ?_⟩
  rw [Function.iterate_succ_apply, h]
  exact hq

section Instrs

variable {k pc : ℕ} {R : ℕ → ℝ} {N : ℕ → ℕ} {Q : State → Prop}

theorem i_rconst {i : ℕ} {c : ℝ} (h : A[pc]? = some (.rconst i c))
    (h' : Reaches A k ⟨pc+1, Function.update R i c, N⟩ Q) : Reaches A (k+1) ⟨pc, R, N⟩ Q :=
  Reaches.one (by simp [nxt, step, h]) h'

theorem i_radd {i j l : ℕ} (h : A[pc]? = some (.radd i j l))
    (h' : Reaches A k ⟨pc+1, Function.update R i (R j + R l), N⟩ Q) :
    Reaches A (k+1) ⟨pc, R, N⟩ Q := Reaches.one (by simp [nxt, step, h]) h'

theorem i_rsub {i j l : ℕ} (h : A[pc]? = some (.rsub i j l))
    (h' : Reaches A k ⟨pc+1, Function.update R i (R j - R l), N⟩ Q) :
    Reaches A (k+1) ⟨pc, R, N⟩ Q := Reaches.one (by simp [nxt, step, h]) h'

theorem i_rmul {i j l : ℕ} (h : A[pc]? = some (.rmul i j l))
    (h' : Reaches A k ⟨pc+1, Function.update R i (R j * R l), N⟩ Q) :
    Reaches A (k+1) ⟨pc, R, N⟩ Q := Reaches.one (by simp [nxt, step, h]) h'

theorem i_rdiv {i j l : ℕ} (h : A[pc]? = some (.rdiv i j l))
    (h' : Reaches A k ⟨pc+1, Function.update R i (R j / R l), N⟩ Q) :
    Reaches A (k+1) ⟨pc, R, N⟩ Q := Reaches.one (by simp [nxt, step, h]) h'

theorem i_rsqrt {i j : ℕ} (h : A[pc]? = some (.rsqrt i j))
    (h' : Reaches A k ⟨pc+1, Function.update R i (Real.sqrt (R j)), N⟩ Q) :
    Reaches A (k+1) ⟨pc, R, N⟩ Q := Reaches.one (by simp [nxt, step, h]) h'

theorem i_rload {i j : ℕ} (h : A[pc]? = some (.rload i j))
    (h' : Reaches A k ⟨pc+1, Function.update R i (R (N j)), N⟩ Q) :
    Reaches A (k+1) ⟨pc, R, N⟩ Q := Reaches.one (by simp [nxt, step, h]) h'

theorem i_rstore {i j : ℕ} (h : A[pc]? = some (.rstore i j))
    (h' : Reaches A k ⟨pc+1, Function.update R (N i) (R j), N⟩ Q) :
    Reaches A (k+1) ⟨pc, R, N⟩ Q := Reaches.one (by simp [nxt, step, h]) h'

theorem i_nconst {i m : ℕ} (h : A[pc]? = some (.nconst i m))
    (h' : Reaches A k ⟨pc+1, R, Function.update N i m⟩ Q) :
    Reaches A (k+1) ⟨pc, R, N⟩ Q := Reaches.one (by simp [nxt, step, h]) h'

theorem i_nadd {i j l : ℕ} (h : A[pc]? = some (.nadd i j l))
    (h' : Reaches A k ⟨pc+1, R, Function.update N i (N j + N l)⟩ Q) :
    Reaches A (k+1) ⟨pc, R, N⟩ Q := Reaches.one (by simp [nxt, step, h]) h'

theorem i_nsub {i j l : ℕ} (h : A[pc]? = some (.nsub i j l))
    (h' : Reaches A k ⟨pc+1, R, Function.update N i (N j - N l)⟩ Q) :
    Reaches A (k+1) ⟨pc, R, N⟩ Q := Reaches.one (by simp [nxt, step, h]) h'

theorem i_rblt_t {i j l : ℕ} (h : A[pc]? = some (.rblt i j l)) (hc : R i < R j)
    (h' : Reaches A k ⟨l, R, N⟩ Q) : Reaches A (k+1) ⟨pc, R, N⟩ Q :=
  Reaches.one (by simp [nxt, step, h, hc]) h'

theorem i_rblt_f {i j l : ℕ} (h : A[pc]? = some (.rblt i j l)) (hc : ¬ R i < R j)
    (h' : Reaches A k ⟨pc+1, R, N⟩ Q) : Reaches A (k+1) ⟨pc, R, N⟩ Q :=
  Reaches.one (by simp [nxt, step, h, hc]) h'

theorem i_nblt_t {i j l : ℕ} (h : A[pc]? = some (.nblt i j l)) (hc : N i < N j)
    (h' : Reaches A k ⟨l, R, N⟩ Q) : Reaches A (k+1) ⟨pc, R, N⟩ Q :=
  Reaches.one (by simp [nxt, step, h, hc]) h'

theorem i_nblt_f {i j l : ℕ} (h : A[pc]? = some (.nblt i j l)) (hc : ¬ N i < N j)
    (h' : Reaches A k ⟨pc+1, R, N⟩ Q) : Reaches A (k+1) ⟨pc, R, N⟩ Q :=
  Reaches.one (by simp [nxt, step, h, hc]) h'

end Instrs

/-- `code` sits in `A` from position `b` on. -/
def At (A : Program) (b : ℕ) (code : List Instr) : Prop :=
  ∀ k, k < code.length → A[b+k]? = code[k]?

theorem At.get {b : ℕ} {code : List Instr} (h : At A b code) (k : ℕ) {x : Instr}
    (hx : code[k]? = some x) : A[b+k]? = some x := by
  have hk : k < code.length := (List.getElem?_eq_some_iff.1 hx).1
  rw [h k hk, hx]

theorem At.left {b : ℕ} {c1 c2 : List Instr} (h : At A b (c1 ++ c2)) : At A b c1 := by
  intro k hk
  rw [h k (by rw [List.length_append]; omega), List.getElem?_append_left hk]

theorem At.right {b : ℕ} {c1 c2 : List Instr} (h : At A b (c1 ++ c2)) :
    At A (b + c1.length) c2 := by
  intro k hk
  rw [add_assoc, h (c1.length + k) (by rw [List.length_append]; omega),
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- Contents of `n` consecutive real cells. -/
def seg (R : ℕ → ℝ) (b n : ℕ) : List ℝ := (List.range n).map fun i => R (b + i)

theorem seg_length (R : ℕ → ℝ) (b n : ℕ) : (seg R b n).length = n := by simp [seg]

theorem seg_succ (R : ℕ → ℝ) (b n : ℕ) : seg R b (n+1) = R b :: seg R (b+1) n := by
  unfold seg
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, Nat.succ_eq_add_one]
  congr 1
  omega

theorem seg_add (R : ℕ → ℝ) (b n m : ℕ) : seg R b (n+m) = seg R b n ++ seg R (b+n) m := by
  unfold seg
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [add_assoc]

theorem seg_congr {R R' : ℕ → ℝ} {b n : ℕ} (h : ∀ x, b ≤ x → x < b + n → R x = R' x) :
    seg R b n = seg R' b n := by
  unfold seg
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.1 hi
  exact h _ (by omega) (by omega)

theorem seg_take (R : ℕ → ℝ) (b n k : ℕ) : (seg R b n).take k = seg R b (min k n) := by
  unfold seg
  rw [← List.map_take, List.take_range]

theorem seg_drop (R : ℕ → ℝ) (b n k : ℕ) : (seg R b n).drop k = seg R (b+k) (n-k) := by
  rcases le_or_gt k n with h | h
  · have e : seg R b n = seg R b k ++ seg R (b+k) (n-k) := by
      rw [← seg_add]; congr 1; omega
    rw [e, List.drop_append_of_le_length (by rw [seg_length])]
    have : (seg R b k).drop k = [] := by
      apply List.drop_eq_nil_of_le; rw [seg_length]
    rw [this, List.nil_append]
  · have : n - k = 0 := by omega
    rw [this, List.drop_eq_nil_of_le (by rw [seg_length]; omega)]
    rfl

end MinDilationTree.Sublinear.Dev.RAM
end

section
set_option autoImplicit false

namespace MinDilationTree.Sublinear.Dev.Sort

open MatMulTimeLP MinDilationTree.Sublinear.Dev.RAM

/-! ### Merge passes on lists -/

noncomputable def mrg (a b : List ℝ) : List ℝ := List.merge a b (fun x y => decide (x ≤ y))

theorem mrg_nil_left (b : List ℝ) : mrg [] b = b := by simp [mrg]

theorem mrg_nil_right (a : List ℝ) : mrg a [] = a := by
  cases a <;> simp [mrg, List.merge]

theorem mrg_cons_le {x y : ℝ} (a b : List ℝ) (h : ¬ y < x) :
    mrg (x :: a) (y :: b) = x :: mrg a (y :: b) := by
  have : x ≤ y := not_lt.1 h
  simp [mrg, this]

theorem mrg_cons_gt {x y : ℝ} (a b : List ℝ) (h : y < x) :
    mrg (x :: a) (y :: b) = y :: mrg (x :: a) b := by
  have : ¬ x ≤ y := not_le.2 h
  simp [mrg, this]

theorem mrg_perm (a b : List ℝ) : (mrg a b).Perm (a ++ b) := List.merge_perm_append _

theorem mrg_length (a b : List ℝ) : (mrg a b).length = a.length + b.length := by
  rw [(mrg_perm a b).length_eq, List.length_append]

theorem mrg_sorted {a b : List ℝ} (ha : a.Pairwise (· ≤ ·)) (hb : b.Pairwise (· ≤ ·)) :
    (mrg a b).Pairwise (· ≤ ·) := by
  have h := List.pairwise_merge (le := fun x y : ℝ => decide (x ≤ y))
    (fun a b c h1 h2 => by
      simp only [decide_eq_true_eq] at h1 h2 ⊢; exact le_trans h1 h2)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a b)
    a b (by simpa using ha) (by simpa using hb)
  simpa [mrg] using h

noncomputable def pass (w : ℕ) (l : List ℝ) : List ℝ :=
  if h : l = [] ∨ w = 0 then l
  else mrg (l.take w) ((l.drop w).take w) ++ pass w (l.drop (w + w))
termination_by l.length
decreasing_by
  push Not at h
  have := List.length_pos_iff.2 h.1
  rw [List.length_drop]
  omega

theorem pass_nil (w : ℕ) : pass w [] = [] := by
  rw [pass]; simp

theorem pass_cons {w : ℕ} {l : List ℝ} (hl : l ≠ []) (hw : w ≠ 0) :
    pass w l = mrg (l.take w) ((l.drop w).take w) ++ pass w (l.drop (w + w)) := by
  conv_lhs => rw [pass]
  rw [dif_neg (by push Not; exact ⟨hl, hw⟩)]

theorem split3 (w : ℕ) (l : List ℝ) :
    l = l.take w ++ (l.drop w).take w ++ l.drop (w+w) := by
  conv_lhs => rw [← List.take_append_drop w l, ← List.take_append_drop w (l.drop w)]
  rw [List.drop_drop, List.append_assoc]

theorem pass_perm (w : ℕ) (l : List ℝ) : (pass w l).Perm l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    by_cases h : l = [] ∨ w = 0
    · rw [pass, dif_pos h]
    push Not at h
    rw [pass_cons h.1 h.2]
    have := List.length_pos_iff.2 h.1
    have h2 := ih (l.drop (w+w)).length (by rw [List.length_drop]; omega) _ rfl
    conv_rhs => rw [split3 w l]
    exact (mrg_perm _ _).append h2

def Runs (w : ℕ) (l : List ℝ) : Prop := ∀ k, ((l.drop (k*w)).take w).Pairwise (· ≤ ·)

theorem runs_one (l : List ℝ) : Runs 1 l := by
  intro k
  rcases h : (l.drop (k*1)).take 1 with _ | ⟨x, t⟩
  · exact List.Pairwise.nil
  · have : ((l.drop (k*1)).take 1).length ≤ 1 := List.length_take_le _ _
    rw [h] at this
    have : t = [] := by
      rcases t with _ | ⟨y, t⟩
      · rfl
      · simp at this
    rw [this]; exact List.pairwise_singleton _ _

theorem runs_sorted {w : ℕ} {l : List ℝ} (h : Runs w l) (hl : l.length ≤ w) :
    l.Pairwise (· ≤ ·) := by
  have := h 0
  rwa [zero_mul, List.drop_zero, List.take_of_length_le hl] at this

theorem pass_runs {w : ℕ} (hw : w ≠ 0) (l : List ℝ) (h : Runs w l) : Runs (w+w) (pass w l) := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    by_cases hl : l = []
    · subst hl
      rw [pass_nil]
      intro k; simp
    have hpos := List.length_pos_iff.2 hl
    rw [pass_cons hl hw]
    have s1 : (l.take w).Pairwise (· ≤ ·) := by
      have := h 0
      rwa [zero_mul, List.drop_zero] at this
    have s2 : ((l.drop w).take w).Pairwise (· ≤ ·) := by
      have := h 1
      rwa [one_mul] at this
    have sm := mrg_sorted s1 s2
    have hr : Runs w (l.drop (w+w)) := by
      intro k
      have := h (k+2)
      have e : (k+2)*w = w + w + k*w := by ring
      rw [e, ← List.drop_drop] at this
      exact this
    have ih' := ih (l.drop (w+w)).length (by rw [List.length_drop]; omega) _ hr rfl
    set M := mrg (l.take w) ((l.drop w).take w) with hM
    have hMlen : M.length ≤ w + w := by
      rw [hM, mrg_length]
      have := List.length_take_le w l
      have := List.length_take_le w (l.drop w)
      omega
    by_cases hr0 : l.drop (w+w) = []
    · rw [hr0, pass_nil, List.append_nil]
      intro k
      rcases k with _ | k
      · rw [zero_mul, List.drop_zero, List.take_of_length_le hMlen]; exact sm
      · have : M.drop ((k+1)*(w+w)) = [] := by
          apply List.drop_eq_nil_of_le
          have : w + w ≤ (k+1)*(w+w) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
          omega
        rw [this]; simp
    · have hlong : w + w < l.length := by
        by_contra hc
        exact hr0 (List.drop_eq_nil_of_le (by omega))
      have hM2 : M.length = w + w := by
        rw [hM, mrg_length, List.length_take, List.length_take, List.length_drop]
        omega
      intro k
      rcases k with _ | k
      · rw [zero_mul, List.drop_zero, List.take_append_of_le_length (le_of_eq hM2.symm),
          List.take_of_length_le hMlen]
        exact sm
      · have e : (k+1)*(w+w) = M.length + k*(w+w) := by rw [hM2]; ring
        rw [e, List.drop_length_add_append]
        exact ih' k

/-! ### The merge sort program -/

/- Registers: `N 7 = 0`, `N 8 = 1`, `N 10` = base of the data, `N 11` = base of the buffer,
`N 24` = number of entries, `N 25` = width. -/

/-- The merge loop (24 instructions). -/
def mergeLoop (g : ℕ) : List Instr :=
  [ .nblt 29 27 (g+2),      -- 0: i < mid ?
    .nblt 7 8 (g+8),        -- 1: left exhausted
    .nblt 30 28 (g+4),      -- 2: j < hi ?
    .nblt 7 8 (g+11),       -- 3: only left
    .rload 1 32,            -- 4
    .rload 2 33,            -- 5
    .rblt 2 1 (g+17),       -- 6: right smaller
    .nblt 7 8 (g+11),       -- 7
    .nblt 30 28 (g+17),     -- 8: only right
    .nblt 7 8 (g+23),       -- 9: exit
    .nblt 7 8 (g+23),       -- 10
    .rload 1 32,            -- 11: take left
    .rstore 31 1,
    .nadd 29 29 8,
    .nadd 32 32 8,
    .nadd 31 31 8,
    .nblt 7 8 g,            -- 16
    .rload 1 33,            -- 17: take right
    .rstore 31 1,
    .nadd 30 30 8,
    .nadd 33 33 8,
    .nadd 31 31 8,
    .nblt 7 8 g ]           -- 22

structure MInv (N : ℕ → ℕ) (D E mid hi i j o : ℕ) : Prop where
  n7 : N 7 = 0
  n8 : N 8 = 1
  n27 : N 27 = mid
  n28 : N 28 = hi
  n29 : N 29 = i
  n30 : N 30 = j
  n31 : N 31 = o
  n32 : N 32 = D + i
  n33 : N 33 = D + j

/-- Registers the merge loop leaves alone. -/
def Same (S : List ℕ) (N N' : ℕ → ℕ) : Prop := ∀ x, x ∉ S → N' x = N x

theorem mergeLoop_spec {A : Program} {g : ℕ} (hA : At A g (mergeLoop g)) (D E mid hi : ℕ) :
    ∀ (c i j o : ℕ) (R : ℕ → ℝ) (N : ℕ → ℕ), c = (mid - i) + (hi - j) → i ≤ mid → j ≤ hi →
      mid ≤ hi → D + hi ≤ E → E ≤ o → 3 ≤ D →
      MInv N D E mid hi i j o →
      Reaches A (16 * c + 8) ⟨g, R, N⟩ (fun s => s.pc = g + 23 ∧
        seg s.R o c = mrg (seg R (D+i) (mid - i)) (seg R (D+j) (hi - j)) ∧
        (∀ x, 3 ≤ x → (x < o ∨ o + c ≤ x) → s.R x = R x) ∧ s.R 0 = R 0 ∧
        Same [29, 30, 31, 32, 33] N s.N) := by
  have I : ∀ k {x : Instr}, (mergeLoop g)[k]? = some x → A[g+k]? = some x := fun k _ h => hA.get k h
  intro c
  induction c with
  | zero =>
    intro i j o R N hc hi' hj hm hDE hEo hD h
    have e1 : i = mid := by omega
    have e2 : j = hi := by omega
    have f1 : ¬ N 29 < N 27 := by rw [h.n29, h.n27]; omega
    have f2 : ¬ N 30 < N 28 := by rw [h.n30, h.n28]; omega
    have j1 : N 7 < N 8 := by rw [h.n7, h.n8]; omega
    refine Reaches.mono (k := 4) ?_ (by omega)
    apply i_nblt_f (I 0 rfl) f1
    apply i_nblt_t (I 1 rfl) j1
    apply i_nblt_f (I 8 rfl) f2
    apply i_nblt_t (I 9 rfl) j1
    apply Reaches.done
    refine ⟨rfl, ?_, fun _ _ _ => rfl, rfl, fun _ _ => rfl⟩
    rw [e1, e2, Nat.sub_self, Nat.sub_self]
    simp [seg, mrg]
  | succ c ih =>
    intro i j o R N hc hi' hj hm hDE hEo hD h
    have j1 : N 7 < N 8 := by rw [h.n7, h.n8]; omega
    -- taking the left element
    have takeL : i < mid → mrg (seg R (D+i) (mid - i)) (seg R (D+j) (hi - j)) =
        R (D+i) :: mrg (seg R (D+(i+1)) (mid - (i+1))) (seg R (D+j) (hi - j)) →
        Reaches A (16 * c + 8 + 6) ⟨g+11, Function.update (Function.update R 1 (R 1)) 1 (R 1), N⟩
          (fun _ => True) → True := fun _ _ _ => trivial
    have goL : ∀ (R0 : ℕ → ℝ), i < mid → (∀ x, 3 ≤ x → R0 x = R x) → R0 0 = R 0 →
        mrg (seg R (D+i) (mid - i)) (seg R (D+j) (hi - j)) =
          R (D+i) :: mrg (seg R (D+(i+1)) (mid - (i+1))) (seg R (D+j) (hi - j)) →
        Reaches A (16 * c + 8 + 6) ⟨g+11, R0, N⟩ (fun s => s.pc = g + 23 ∧
          seg s.R o (c+1) = mrg (seg R (D+i) (mid - i)) (seg R (D+j) (hi - j)) ∧
          (∀ x, 3 ≤ x → (x < o ∨ o + (c+1) ≤ x) → s.R x = R x) ∧ s.R 0 = R 0 ∧
          Same [29, 30, 31, 32, 33] N s.N) := by
      intro R0 him hR0 h00 hm'
      apply i_rload (I 11 rfl)
      apply i_rstore (I 12 rfl)
      apply i_nadd (I 13 rfl)
      apply i_nadd (I 14 rfl)
      apply i_nadd (I 15 rfl)
      have hv : R0 (N 32) = R (D+i) := by rw [h.n32]; exact hR0 _ (by omega)
      set R1 := Function.update (Function.update R0 1 (R0 (N 32))) (N 31)
        (Function.update R0 1 (R0 (N 32)) 1) with hR1
      set N1 := Function.update (Function.update (Function.update N 29 (N 29 + N 8)) 32
        (Function.update N 29 (N 29 + N 8) 32 + Function.update N 29 (N 29 + N 8) 8)) 31
        (Function.update (Function.update N 29 (N 29 + N 8)) 32
        (Function.update N 29 (N 29 + N 8) 32 + Function.update N 29 (N 29 + N 8) 8) 31 +
         Function.update (Function.update N 29 (N 29 + N 8)) 32
        (Function.update N 29 (N 29 + N 8) 32 + Function.update N 29 (N 29 + N 8) 8) 8) with hN1
      have R1o : R1 o = R (D+i) := by
        rw [hR1, h.n31, Function.update_self, Function.update_self, hv]
      have R1x : ∀ x, 3 ≤ x → x ≠ o → R1 x = R x := by
        intro x hx hxo
        rw [hR1, h.n31, Function.update_of_ne hxo, Function.update_of_ne (by omega), hR0 x hx]
      have R10 : R1 0 = R 0 := by
        rw [hR1, h.n31, Function.update_of_ne (by omega), Function.update_of_ne (by omega), h00]
      have N1s : Same [29, 31, 32] N N1 := by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
        rw [hN1]
        simp [Function.update_apply, hx.1, hx.2.1, hx.2.2]
      have h1 : MInv N1 D E mid hi (i+1) j (o+1) := by
        constructor
        · rw [N1s 7 (by simp)]; exact h.n7
        · rw [N1s 8 (by simp)]; exact h.n8
        · rw [N1s 27 (by simp)]; exact h.n27
        · rw [N1s 28 (by simp)]; exact h.n28
        · simp [hN1, Function.update_apply, h.n29, h.n8]
        · rw [N1s 30 (by simp)]; exact h.n30
        · simp [hN1, Function.update_apply, h.n31, h.n8]
        · simp [hN1, Function.update_apply, h.n32, h.n8, add_assoc]
        · rw [N1s 33 (by simp)]; exact h.n33
      have j2 : N1 7 < N1 8 := by rw [h1.n7, h1.n8]; omega
      refine Reaches.mono (k := (16 * c + 8) + 1) ?_ (by omega)
      apply i_nblt_t (I 16 rfl) j2
      refine Reaches.seq (ih (i+1) j (o+1) R1 N1 (by omega) (by omega) hj hm hDE (by omega) hD h1)
        (k2 := 0) ?_ (by omega)
      rintro s ⟨spc, sseg, sfr, s0, sN⟩
      apply Reaches.done
      have e1 : seg R1 (D+(i+1)) (mid - (i+1)) = seg R (D+(i+1)) (mid - (i+1)) :=
        seg_congr fun x x1 x2 => R1x x (by omega) (by omega)
      have e2 : seg R1 (D+j) (hi - j) = seg R (D+j) (hi - j) :=
        seg_congr fun x x1 x2 => R1x x (by omega) (by omega)
      refine ⟨spc, ?_, ?_, s0.trans R10, ?_⟩
      · rw [seg_succ, sseg, e1, e2, hm', sfr o (by omega) (Or.inl (by omega)), R1o]
      · intro x hx hxo
        rw [sfr x hx (by omega), R1x x hx (by omega)]
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
        rw [sN x (by simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2]),
          N1s x (by simp [hx.1, hx.2.2.1, hx.2.2.2.1])]
    have goR : ∀ (R0 : ℕ → ℝ), j < hi → (∀ x, 3 ≤ x → R0 x = R x) → R0 0 = R 0 →
        mrg (seg R (D+i) (mid - i)) (seg R (D+j) (hi - j)) =
          R (D+j) :: mrg (seg R (D+i) (mid - i)) (seg R (D+(j+1)) (hi - (j+1))) →
        Reaches A (16 * c + 8 + 6) ⟨g+17, R0, N⟩ (fun s => s.pc = g + 23 ∧
          seg s.R o (c+1) = mrg (seg R (D+i) (mid - i)) (seg R (D+j) (hi - j)) ∧
          (∀ x, 3 ≤ x → (x < o ∨ o + (c+1) ≤ x) → s.R x = R x) ∧ s.R 0 = R 0 ∧
          Same [29, 30, 31, 32, 33] N s.N) := by
      intro R0 hjm hR0 h00 hm'
      apply i_rload (I 17 rfl)
      apply i_rstore (I 18 rfl)
      apply i_nadd (I 19 rfl)
      apply i_nadd (I 20 rfl)
      apply i_nadd (I 21 rfl)
      have hv : R0 (N 33) = R (D+j) := by rw [h.n33]; exact hR0 _ (by omega)
      set R1 := Function.update (Function.update R0 1 (R0 (N 33))) (N 31)
        (Function.update R0 1 (R0 (N 33)) 1) with hR1
      set N1 := Function.update (Function.update (Function.update N 30 (N 30 + N 8)) 33
        (Function.update N 30 (N 30 + N 8) 33 + Function.update N 30 (N 30 + N 8) 8)) 31
        (Function.update (Function.update N 30 (N 30 + N 8)) 33
        (Function.update N 30 (N 30 + N 8) 33 + Function.update N 30 (N 30 + N 8) 8) 31 +
         Function.update (Function.update N 30 (N 30 + N 8)) 33
        (Function.update N 30 (N 30 + N 8) 33 + Function.update N 30 (N 30 + N 8) 8) 8) with hN1
      have R1o : R1 o = R (D+j) := by
        rw [hR1, h.n31, Function.update_self, Function.update_self, hv]
      have R1x : ∀ x, 3 ≤ x → x ≠ o → R1 x = R x := by
        intro x hx hxo
        rw [hR1, h.n31, Function.update_of_ne hxo, Function.update_of_ne (by omega), hR0 x hx]
      have R10 : R1 0 = R 0 := by
        rw [hR1, h.n31, Function.update_of_ne (by omega), Function.update_of_ne (by omega), h00]
      have N1s : Same [30, 31, 33] N N1 := by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
        rw [hN1]
        simp [Function.update_apply, hx.1, hx.2.1, hx.2.2]
      have h1 : MInv N1 D E mid hi i (j+1) (o+1) := by
        constructor
        · rw [N1s 7 (by simp)]; exact h.n7
        · rw [N1s 8 (by simp)]; exact h.n8
        · rw [N1s 27 (by simp)]; exact h.n27
        · rw [N1s 28 (by simp)]; exact h.n28
        · rw [N1s 29 (by simp)]; exact h.n29
        · simp [hN1, Function.update_apply, h.n30, h.n8]
        · simp [hN1, Function.update_apply, h.n31, h.n8]
        · rw [N1s 32 (by simp)]; exact h.n32
        · simp [hN1, Function.update_apply, h.n33, h.n8, add_assoc]
      have j2 : N1 7 < N1 8 := by rw [h1.n7, h1.n8]; omega
      refine Reaches.mono (k := (16 * c + 8) + 1) ?_ (by omega)
      apply i_nblt_t (I 22 rfl) j2
      refine Reaches.seq (ih i (j+1) (o+1) R1 N1 (by omega) hi' (by omega) hm hDE (by omega) hD h1)
        (k2 := 0) ?_ (by omega)
      rintro s ⟨spc, sseg, sfr, s0, sN⟩
      apply Reaches.done
      have e1 : seg R1 (D+i) (mid - i) = seg R (D+i) (mid - i) :=
        seg_congr fun x x1 x2 => R1x x (by omega) (by omega)
      have e2 : seg R1 (D+(j+1)) (hi - (j+1)) = seg R (D+(j+1)) (hi - (j+1)) :=
        seg_congr fun x x1 x2 => R1x x (by omega) (by omega)
      refine ⟨spc, ?_, ?_, s0.trans R10, ?_⟩
      · rw [seg_succ, sseg, e1, e2, hm', sfr o (by omega) (Or.inl (by omega)), R1o]
      · intro x hx hxo
        rw [sfr x hx (by omega), R1x x hx (by omega)]
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
        rw [sN x (by simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2]),
          N1s x (by simp [hx.2.1, hx.2.2.1, hx.2.2.2.2])]
    have headL : i < mid → seg R (D+i) (mid - i) = R (D+i) :: seg R (D+(i+1)) (mid - (i+1)) := by
      intro h'
      have : mid - i = (mid - (i+1)) + 1 := by omega
      rw [this, seg_succ, add_assoc]
    have headR : j < hi → seg R (D+j) (hi - j) = R (D+j) :: seg R (D+(j+1)) (hi - (j+1)) := by
      intro h'
      have : hi - j = (hi - (j+1)) + 1 := by omega
      rw [this, seg_succ, add_assoc]
    by_cases him : i < mid
    · have t1 : N 29 < N 27 := by rw [h.n29, h.n27]; exact him
      by_cases hjm : j < hi
      · have t2 : N 30 < N 28 := by rw [h.n30, h.n28]; exact hjm
        refine Reaches.mono (k := (16 * c + 8 + 6) + 6) ?_ (by omega)
        apply i_nblt_t (I 0 rfl) t1
        apply i_nblt_t (I 2 rfl) t2
        apply i_rload (I 4 rfl)
        apply i_rload (I 5 rfl)
        set R2 := Function.update (Function.update R 1 (R (N 32))) 2
          (Function.update R 1 (R (N 32)) (N 33)) with hR2
        have a1 : R2 1 = R (D+i) := by
          rw [hR2, Function.update_of_ne (by omega), Function.update_self, h.n32]
        have a2 : R2 2 = R (D+j) := by
          rw [hR2, Function.update_self, Function.update_of_ne (by rw [h.n33]; omega), h.n33]
        have R2x : ∀ x, 3 ≤ x → R2 x = R x := by
          intro x hx
          rw [hR2, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        have R20 : R2 0 = R 0 := by
          rw [hR2, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        by_cases hlt : R (D+j) < R (D+i)
        · apply i_rblt_t (I 6 rfl) (by rw [a2, a1]; exact hlt)
          refine Reaches.mono (goR R2 hjm R2x R20 ?_) (by omega)
          rw [headL him, headR hjm, mrg_cons_gt _ _ hlt]
        · apply i_rblt_f (I 6 rfl) (by rw [a2, a1]; exact hlt)
          apply i_nblt_t (I 7 rfl) j1
          refine goL R2 him R2x R20 ?_
          rw [headL him, headR hjm, mrg_cons_le _ _ hlt]
      · have f2 : ¬ N 30 < N 28 := by rw [h.n30, h.n28]; exact hjm
        have e : hi - j = 0 := by omega
        refine Reaches.mono (k := (16 * c + 8 + 6) + 3) ?_ (by omega)
        apply i_nblt_t (I 0 rfl) t1
        apply i_nblt_f (I 2 rfl) f2
        apply i_nblt_t (I 3 rfl) j1
        refine goL R him (fun _ _ => rfl) rfl ?_
        rw [headL him, e]
        have : seg R (D+j) 0 = [] := rfl
        rw [this, mrg_nil_right, mrg_nil_right]
    · have f1 : ¬ N 29 < N 27 := by rw [h.n29, h.n27]; exact him
      have hjm : j < hi := by omega
      have t2 : N 30 < N 28 := by rw [h.n30, h.n28]; exact hjm
      have e : mid - i = 0 := by omega
      refine Reaches.mono (k := (16 * c + 8 + 6) + 3) ?_ (by omega)
      apply i_nblt_f (I 0 rfl) f1
      apply i_nblt_t (I 1 rfl) j1
      apply i_nblt_t (I 8 rfl) t2
      refine goR R hjm (fun _ _ => rfl) rfl ?_
      rw [headR hjm, e]
      have : seg R (D+i) 0 = [] := rfl
      rw [this, mrg_nil_left, mrg_nil_left]

/-- Set up one merge (11 instructions), merge, advance `lo`. Total 11 + 23 + 3 instructions. -/
def passBody (l done : ℕ) : List Instr :=
  [ .nblt 26 24 (l+2),        -- 0: lo < m ?
    .nblt 7 8 done,           -- 1
    .nadd 27 26 25,           -- 2: mid = lo + w
    .nblt 24 27 (l+5),        -- 3
    .nblt 7 8 (l+6),          -- 4
    .nadd 27 24 7,            -- 5
    .nadd 28 27 25,           -- 6: hi = mid + w
    .nblt 24 28 (l+9),        -- 7
    .nblt 7 8 (l+10),         -- 8
    .nadd 28 24 7,            -- 9
    .nadd 29 26 7,            -- 10: i = lo
    .nadd 30 27 7,            -- 11: j = mid
    .nadd 31 11 26,           -- 12: o = E + lo
    .nadd 32 10 29,           -- 13
    .nadd 33 10 30 ]          -- 14
  ++ mergeLoop (l+15) ++      -- 15 .. 37
  [ .nadd 26 26 25,           -- 38
    .nadd 26 26 25,
    .nblt 7 8 l ]             -- 40

theorem two_blocks (R : ℕ → ℝ) (D lo w m d mid hi : ℕ) (hd : d = m - lo) (hlo : lo < m)
    (hw : 0 < w) (hmid : mid = min (lo + w) m) (hhi : hi = min (mid + w) m) :
    (seg R (D+lo) d).take w = seg R (D+lo) (mid - lo) ∧
    ((seg R (D+lo) d).drop w).take w = seg R (D+mid) (hi - mid) := by
  rw [seg_drop, seg_take, seg_take]
  rcases le_or_gt (lo+w) m with h | h
  · have a : mid = lo + w := by omega
    have b : min w d = mid - lo := by omega
    have c : min w (d - w) = hi - mid := by
      clear hmid
      omega
    have e : D + lo + w = D + mid := by omega
    rw [b, c, e]
    exact ⟨rfl, rfl⟩
  · have a : mid = m := by omega
    have a' : hi = m := by
      clear hmid
      omega
    have b : min w d = mid - lo := by omega
    have c : min w (d - w) = 0 := by omega
    have e : hi - mid = 0 := by omega
    rw [b, c, e]
    exact ⟨rfl, by simp only [seg, List.range_zero, List.map_nil]⟩

theorem passBody_spec {A : Program} {l done : ℕ} (hA : At A l (passBody l done))
    (D E m w : ℕ) (hw : 0 < w) (hDE : D + m ≤ E) (hD : 3 ≤ D) :
    ∀ (d lo : ℕ) (R : ℕ → ℝ) (N : ℕ → ℕ), d = m - lo →
      N 7 = 0 → N 8 = 1 → N 10 = D → N 11 = E → N 24 = m → N 25 = w → N 26 = lo →
      Reaches A (48 * d + 4) ⟨l, R, N⟩ (fun s => s.pc = done ∧
        seg s.R (E+lo) d = pass w (seg R (D+lo) d) ∧
        (∀ x, 3 ≤ x → (x < E + lo ∨ E + m ≤ x) → s.R x = R x) ∧ s.R 0 = R 0 ∧
        Same [26, 27, 28, 29, 30, 31, 32, 33] N s.N) := by
  have hpre : At A l (passBody l done) := hA
  unfold passBody at hpre
  have h1 := hpre.left.left
  have hm : At A (l+15) (mergeLoop (l+15)) := by
    have := hpre.left.right
    simpa using this
  have h3 : At A (l+38) [ Instr.nadd 26 26 25, .nadd 26 26 25, .nblt 7 8 l ] := by
    have := hpre.right
    simpa [mergeLoop] using this
  have I : ∀ k {x : Instr}, _ → A[l+k]? = some x := fun k _ h => h1.get k h
  have J : ∀ k {x : Instr}, _ → A[l+38+k]? = some x := fun k _ h => h3.get k h
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro lo R N hd n7 n8 n10 n11 n24 n25 n26
    have j1 : N 7 < N 8 := by omega
    by_cases hlo : lo < m
    swap
    · have f : ¬ N 26 < N 24 := by omega
      have d0 : d = 0 := by omega
      refine Reaches.mono (k := 2) ?_ (by omega)
      apply i_nblt_f (I 0 rfl) f
      apply i_nblt_t (I 1 rfl) j1
      apply Reaches.done
      refine ⟨rfl, ?_, fun _ _ _ => rfl, rfl, fun _ _ => rfl⟩
      rw [d0]
      exact (pass_nil w).symm
    set mid := min (lo + w) m with hmid
    set hi := min (mid + w) m with hhi
    -- set-up of the registers
    have setup : Reaches A 15 ⟨l, R, N⟩ (fun s => s.pc = l+15 ∧ s.R = R ∧
        MInv s.N D E mid hi lo mid (E+lo) ∧ Same [27, 28, 29, 30, 31, 32, 33] N s.N) := by
      have t0 : N 26 < N 24 := by omega
      have step1 : ∀ N' : ℕ → ℕ, N' 27 = mid → Same [27] N N' →
          Reaches A 9 ⟨l+6, R, N'⟩ (fun s => s.pc = l+15 ∧ s.R = R ∧
            MInv s.N D E mid hi lo mid (E+lo) ∧ Same [27, 28, 29, 30, 31, 32, 33] N s.N) := by
        intro N' e27 hs
        have v : ∀ x, x ≠ 27 → N' x = N x := fun x hx => hs x (by simpa using hx)
        have step2 : ∀ N'' : ℕ → ℕ, N'' 28 = hi → Same [28] N' N'' →
            Reaches A 5 ⟨l+10, R, N''⟩ (fun s => s.pc = l+15 ∧ s.R = R ∧
              MInv s.N D E mid hi lo mid (E+lo) ∧ Same [27, 28, 29, 30, 31, 32, 33] N s.N) := by
          intro N'' e28 hs'
          have v' : ∀ x, x ≠ 27 → x ≠ 28 → N'' x = N x := fun x hx hy => by
            rw [hs' x (by simpa using hy), v x hx]
          have e27' : N'' 27 = mid := by rw [hs' 27 (by simp), e27]
          apply i_nadd (I 10 rfl)
          apply i_nadd (I 11 rfl)
          apply i_nadd (I 12 rfl)
          apply i_nadd (I 13 rfl)
          apply i_nadd (I 14 rfl)
          apply Reaches.done
          refine ⟨rfl, rfl, ?_, ?_⟩
          · constructor <;>
              simp [Function.update_apply, v' 7 (by omega) (by omega), v' 8 (by omega) (by omega),
                v' 26 (by omega) (by omega), v' 10 (by omega) (by omega),
                v' 11 (by omega) (by omega), e27', e28, n7, n8, n26, n10, n11]
          · intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
            obtain ⟨x27, x28, x29, x30, x31, x32, x33⟩ := hx
            simp only [Function.update_apply, if_neg x29, if_neg x30, if_neg x31, if_neg x32,
              if_neg x33]
            exact v' x x27 x28
        apply i_nadd (I 6 rfl)
        set N2 := Function.update N' 28 (N' 27 + N' 25) with hN2
        have a1 : N2 28 = mid + w := by
          rw [hN2, Function.update_self, e27, v 25 (by omega), n25]
        have a2 : N2 24 = m := by
          rw [hN2, Function.update_of_ne (by omega), v 24 (by omega), n24]
        have a7 : N2 7 < N2 8 := by
          rw [hN2, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            v 7 (by omega), v 8 (by omega)]
          exact j1
        by_cases c : m < mid + w
        · apply i_nblt_t (I 7 rfl) (by rw [a2, a1]; exact c)
          apply i_nadd (I 9 rfl)
          refine Reaches.mono (step2 _ ?_ ?_) (by omega)
          · rw [Function.update_self, a2, hN2, Function.update_of_ne (by omega), v 7 (by omega), n7]
            omega
          · intro x hx
            have hx' : x ≠ 28 := by simpa using hx
            rw [Function.update_of_ne hx', hN2, Function.update_of_ne hx']
        · apply i_nblt_f (I 7 rfl) (by rw [a2, a1]; exact c)
          apply i_nblt_t (I 8 rfl) a7
          refine Reaches.mono (step2 N2 (by rw [a1]; omega) ?_) (by omega)
          intro x hx
          have hx' : x ≠ 28 := by simpa using hx
          rw [hN2, Function.update_of_ne hx']
      apply i_nblt_t (I 0 rfl) t0
      apply i_nadd (I 2 rfl)
      set N1 := Function.update N 27 (N 26 + N 25) with hN1
      have a1 : N1 27 = lo + w := by rw [hN1, Function.update_self, n26, n25]
      have a2 : N1 24 = m := by rw [hN1, Function.update_of_ne (by omega), n24]
      have a7 : N1 7 < N1 8 := by
        rw [hN1, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact j1
      by_cases c : m < lo + w
      · apply i_nblt_t (I 3 rfl) (by rw [a2, a1]; exact c)
        apply i_nadd (I 5 rfl)
        refine Reaches.mono (step1 _ ?_ ?_) (by omega)
        · rw [Function.update_self, a2, hN1, Function.update_of_ne (by omega), n7]
          omega
        · intro x hx
          have hx' : x ≠ 27 := by simpa using hx
          rw [Function.update_of_ne hx', hN1, Function.update_of_ne hx']
      · apply i_nblt_f (I 3 rfl) (by rw [a2, a1]; exact c)
        apply i_nblt_t (I 4 rfl) a7
        refine Reaches.mono (step1 N1 (by rw [a1]; omega) ?_) (by omega)
        intro x hx
        have hx' : x ≠ 27 := by simpa using hx
        rw [hN1, Function.update_of_ne hx']
    have lomid : lo ≤ mid := by omega
    have midhi : mid ≤ hi := by omega
    have lohi : lo < hi := by omega
    set c := (mid - lo) + (hi - mid) with hc
    have hcval : c = hi - lo := by omega
    set lo' := lo + w + w with hlo'
    have rest : (m - lo') < d := by omega
    have dsplit : d = c + (m - lo') := by omega
    have cpos : 1 ≤ c := by omega
    have hik : lo' < m → lo + c = lo' := fun h => by omega
    have hie : lo + c ≤ m := by omega
    have blocks := fun R'' : ℕ → ℝ => two_blocks R'' D lo w m d mid hi hd hlo hw hmid hhi
    have hiE : hi ≤ m := by omega
    clear_value c mid hi
    clear hmid hhi
    refine Reaches.seq (k1 := 15) (k2 := (16 * c + 8) + (3 + (48 * (m - lo') + 4))) setup ?_ ?_
    swap
    · omega
    rintro s ⟨spc, sR, sinv, sN⟩
    obtain ⟨pc, R', N'⟩ := s
    simp only at spc sR sinv sN
    subst spc sR
    refine Reaches.seq (mergeLoop_spec hm D E mid hi c lo mid (E+lo) R' N' hc lomid midhi midhi
      (by omega) (by omega) hD sinv) (k2 := 3 + (48 * (m - lo') + 4)) ?_ le_rfl
    rintro ⟨pc, R1, N1⟩ ⟨spc, sseg, sfr, s0, sM⟩
    simp only at spc sseg sfr s0 sM
    subst spc
    have keep : ∀ x, x ∉ [26, 27, 28, 29, 30, 31, 32, 33] → N1 x = N x := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      obtain ⟨_, x27, x28, x29, x30, x31, x32, x33⟩ := hx
      rw [sM x (by simp [x29, x30, x31, x32, x33]),
        sN x (by simp [x27, x28, x29, x30, x31, x32, x33])]
    have k25 : N1 25 = w := by rw [sM 25 (by simp), sN 25 (by simp), n25]
    have k26 : N1 26 = lo := by rw [sM 26 (by simp), sN 26 (by simp), n26]
    have e38 : l + 15 + 23 = l + 38 + 0 := by omega
    rw [e38]
    refine Reaches.seq (k1 := 3) (k2 := 48 * (m - lo') + 4)
      (P := fun s => s.pc = l ∧ s.R = R1 ∧ s.N 26 = lo' ∧ Same [26] N1 s.N) ?_ ?_ le_rfl
    · apply i_nadd (J 0 rfl)
      apply i_nadd (J 1 rfl)
      apply i_nblt_t (J 2 rfl)
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          keep 7 (by simp), keep 8 (by simp)]
        exact j1
      apply Reaches.done
      refine ⟨rfl, rfl, ?_, ?_⟩
      · simp only
        rw [Function.update_self, Function.update_self, Function.update_of_ne (by omega),
          k26, k25]
      · intro x hx
        have hx' : x ≠ 26 := by simpa using hx
        simp only
        rw [Function.update_of_ne hx', Function.update_of_ne hx']
    rintro ⟨pc, R2, N2⟩ ⟨spc, sR, s26, sS⟩
    simp only at spc sR s26 sS
    subst spc sR
    have k2 : ∀ x, x ∉ [26, 27, 28, 29, 30, 31, 32, 33] → N2 x = N x := by
      intro x hx
      have : x ≠ 26 := by
        intro h; apply hx; rw [h]; simp
      rw [sS x (by simpa using this), keep x hx]
    refine Reaches.mono (ih (m - lo') rest lo' R2 N2 rfl
      (by rw [k2 7 (by simp), n7]) (by rw [k2 8 (by simp), n8]) (by rw [k2 10 (by simp), n10])
      (by rw [k2 11 (by simp), n11]) (by rw [k2 24 (by simp), n24])
      (by rw [sS 25 (by simp), k25]) s26) le_rfl |>.seq (k2 := 0) ?_ le_rfl
    rintro s ⟨spc, sseg', sfr', s0', sN'⟩
    apply Reaches.done
    have hin : ∀ x, D ≤ x → x < D + m → R2 x = R' x := fun x x1 x2 =>
      sfr x (by omega) (Or.inl (by omega))
    -- split off the first block
    have hl : seg R' (D+lo) d ≠ [] := by
      intro h
      have := congrArg List.length h
      rw [seg_length, List.length_nil] at this
      omega
    obtain ⟨t1, t2⟩ := blocks R'
    have t3 : pass w ((seg R' (D+lo) d).drop (w+w)) = pass w (seg R2 (D+lo') (m - lo')) := by
      rw [seg_drop]
      rcases lt_or_ge lo' m with h | h
      · have e1 : D + lo + (w + w) = D + lo' := by omega
        have e2 : d - (w+w) = m - lo' := by omega
        rw [e1, e2]
        congr 1
        exact seg_congr fun x x1 x2 => (hin x (by omega) (by omega)).symm
      · have e1 : d - (w+w) = 0 := by omega
        have e2 : m - lo' = 0 := by omega
        rw [e1, e2]; simp only [seg, List.range_zero, List.map_nil]
    refine ⟨spc, ?_, ?_, s0'.trans s0, ?_⟩
    · rw [pass_cons hl (by omega), t1, t2, t3]
      conv_lhs => rw [dsplit, seg_add]
      congr 1
      · rw [← sseg]
        exact seg_congr fun x x1 x2 => sfr' x (by omega) (Or.inl (by omega))
      · rcases lt_or_ge lo' m with h | h
        · have e : E + lo + c = E + lo' := by rw [add_assoc, hik h]
          rw [e]; exact sseg'
        · have e : m - lo' = 0 := by omega
          rw [e]; simp only [seg, List.range_zero, List.map_nil, pass_nil]
    · intro x hx hxo
      rw [sfr' x hx (by omega), sfr x hx (by omega)]
    · intro x hx
      rw [sN' x hx, k2 x hx]

/-- Copy `N 24` cells from the buffer back to the data (9 instructions). -/
def copyBack (c out : ℕ) : List Instr :=
  [ .nblt 34 24 (c+2),
    .nblt 7 8 out,
    .nadd 35 11 34,
    .nadd 36 10 34,
    .rload 0 35,
    .rstore 36 0,
    .nadd 34 34 8,
    .nblt 7 8 c ]

theorem copyBack_spec {A : Program} {c out : ℕ} (hA : At A c (copyBack c out))
    (D E m : ℕ) (hDE : D + m ≤ E) (hD : 3 ≤ D) :
    ∀ (d t : ℕ) (R : ℕ → ℝ) (N : ℕ → ℕ), d = m - t →
      N 7 = 0 → N 8 = 1 → N 10 = D → N 11 = E → N 24 = m → N 34 = t →
      Reaches A (8 * d + 2) ⟨c, R, N⟩ (fun s => s.pc = out ∧
        (∀ x, t ≤ x → x < m → s.R (D+x) = R (E+x)) ∧
        (∀ x, x ≠ 0 → (x < D + t ∨ D + m ≤ x) → s.R x = R x) ∧
        Same [34, 35, 36] N s.N) := by
  have I : ∀ k {x : Instr}, _ → A[c+k]? = some x := fun k _ h => hA.get k h
  intro d
  induction d with
  | zero =>
    intro t R N hd n7 n8 n10 n11 n24 n34
    have f : ¬ N 34 < N 24 := by omega
    have j1 : N 7 < N 8 := by omega
    apply i_nblt_f (I 0 rfl) f
    apply i_nblt_t (I 1 rfl) j1
    apply Reaches.done
    exact ⟨rfl, fun x x1 x2 => by omega, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | succ d ih =>
    intro t R N hd n7 n8 n10 n11 n24 n34
    have tm : t < m := by omega
    have f : N 34 < N 24 := by omega
    refine Reaches.mono (k := (8 * d + 2) + 7) ?_ (by omega)
    apply i_nblt_t (I 0 rfl) f
    apply i_nadd (I 2 rfl)
    apply i_nadd (I 3 rfl)
    apply i_rload (I 4 rfl)
    apply i_rstore (I 5 rfl)
    apply i_nadd (I 6 rfl)
    set N1 := Function.update (Function.update (Function.update N 35 (N 11 + N 34)) 36
      (Function.update N 35 (N 11 + N 34) 10 + Function.update N 35 (N 11 + N 34) 34)) 34
      (Function.update (Function.update N 35 (N 11 + N 34)) 36
      (Function.update N 35 (N 11 + N 34) 10 + Function.update N 35 (N 11 + N 34) 34) 34 +
      Function.update (Function.update N 35 (N 11 + N 34)) 36
      (Function.update N 35 (N 11 + N 34) 10 + Function.update N 35 (N 11 + N 34) 34) 8) with hN1
    have N1s : Same [34, 35, 36] N N1 := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      rw [hN1]
      simp [Function.update_apply, hx.1, hx.2.1, hx.2.2]
    have n34' : N1 34 = t + 1 := by
      rw [hN1]; simp [Function.update_apply, n34, n8]
    have j2 : N1 7 < N1 8 := by
      rw [N1s 7 (by simp), N1s 8 (by simp)]; omega
    apply i_nblt_t (I 7 rfl) j2
    set R1 := Function.update (Function.update R 0 (R (Function.update (Function.update N 35 (N 11 + N 34)) 36
      (Function.update N 35 (N 11 + N 34) 10 + Function.update N 35 (N 11 + N 34) 34) 35)))
      (Function.update (Function.update N 35 (N 11 + N 34)) 36
      (Function.update N 35 (N 11 + N 34) 10 + Function.update N 35 (N 11 + N 34) 34) 36)
      (Function.update R 0 (R (Function.update (Function.update N 35 (N 11 + N 34)) 36
      (Function.update N 35 (N 11 + N 34) 10 + Function.update N 35 (N 11 + N 34) 34) 35)) 0) with hR1
    have R1e : R1 = Function.update (Function.update R 0 (R (E+t))) (D+t) (R (E+t)) := by
      rw [hR1]
      simp [Function.update_apply, n11, n34, n10]
    refine (ih (t+1) R1 N1 (by omega) (by rw [N1s 7 (by simp), n7]) (by rw [N1s 8 (by simp), n8])
      (by rw [N1s 10 (by simp), n10]) (by rw [N1s 11 (by simp), n11])
      (by rw [N1s 24 (by simp), n24]) n34').seq (k2 := 0) ?_ le_rfl
    rintro s ⟨spc, sc, sfr, sN⟩
    apply Reaches.done
    refine ⟨spc, ?_, ?_, ?_⟩
    · intro x x1 x2
      rcases x1.eq_or_lt with h | h
      · subst h
        rw [sfr (D+t) (by omega) (Or.inl (by omega)), R1e, Function.update_self]
      · rw [sc x h x2, R1e, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · intro x x0 hx
      rw [sfr x x0 (by omega), R1e, Function.update_of_ne (by omega), Function.update_of_ne x0]
    · intro x hx
      rw [sN x hx, N1s x hx]

/-- The whole bottom-up merge sort. -/
def sortCode (s out : ℕ) : List Instr :=
  [ .nconst 25 1,                       -- 0
    .nblt 25 24 (s+3),                  -- 1: w < m ?
    .nblt 7 8 out,                      -- 2
    .nconst 26 0 ]                      -- 3
  ++ passBody (s+4) (s+45) ++           -- 4 .. 44
  [ .nconst 34 0 ]                      -- 45
  ++ copyBack (s+46) (s+54) ++          -- 46 .. 53
  [ .nadd 25 25 25,                     -- 54
    .nblt 7 8 (s+1) ]                   -- 55

theorem sort_loop {A : Program} {s out : ℕ} (hA : At A s (sortCode s out))
    (D E m : ℕ) (hDE : D + m ≤ E) (hD : 3 ≤ D) (l0 : List ℝ) :
    ∀ (e w : ℕ) (R : ℕ → ℝ) (N : ℕ → ℕ), 0 < w → m ≤ w * 2 ^ e →
      (seg R D m).Perm l0 → Runs w (seg R D m) →
      N 7 = 0 → N 8 = 1 → N 10 = D → N 11 = E → N 24 = m → N 25 = w →
      Reaches A (e * (64 * m + 20) + 2) ⟨s+1, R, N⟩ (fun st => st.pc = out ∧
        (seg st.R D m).Perm l0 ∧ (seg st.R D m).Pairwise (· ≤ ·) ∧
        (∀ x, 3 ≤ x → (x < D ∨ E + m ≤ x ∨ (D + m ≤ x ∧ x < E)) → st.R x = R x) ∧
        Same [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] N st.N) := by
  have hA' := hA
  unfold sortCode at hA'
  have h0 : At A s [Instr.nconst 25 1, .nblt 25 24 (s+3), .nblt 7 8 out, .nconst 26 0] :=
    hA'.left.left.left.left
  have hp : At A (s+4) (passBody (s+4) (s+45)) := by
    have := hA'.left.left.left.right
    simpa using this
  have h45 : At A (s+45) [Instr.nconst 34 0] := by
    have := hA'.left.left.right
    simpa [passBody, mergeLoop] using this
  have hc : At A (s+46) (copyBack (s+46) (s+54)) := by
    have := hA'.left.right
    simpa [passBody, mergeLoop] using this
  have h54 : At A (s+54) [Instr.nadd 25 25 25, .nblt 7 8 (s+1)] := by
    have := hA'.right
    simpa [passBody, mergeLoop, copyBack] using this
  have I : ∀ k {x : Instr}, _ → A[s+k]? = some x := fun k _ h => h0.get k h
  have exit : ∀ (w : ℕ) (R : ℕ → ℝ) (N : ℕ → ℕ), m ≤ w →
      (seg R D m).Perm l0 → Runs w (seg R D m) →
      N 7 = 0 → N 8 = 1 → N 24 = m → N 25 = w →
      Reaches A 2 ⟨s+1, R, N⟩ (fun st => st.pc = out ∧
        (seg st.R D m).Perm l0 ∧ (seg st.R D m).Pairwise (· ≤ ·) ∧
        (∀ x, 3 ≤ x → (x < D ∨ E + m ≤ x ∨ (D + m ≤ x ∧ x < E)) → st.R x = R x) ∧
        Same [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] N st.N) := by
    intro w R N hw hp' hr n7 n8 n24 n25
    have f : ¬ N 25 < N 24 := by omega
    have j1 : N 7 < N 8 := by omega
    apply i_nblt_f (I 1 rfl) f
    apply i_nblt_t (I 2 rfl) j1
    apply Reaches.done
    exact ⟨rfl, hp', runs_sorted hr (by rw [seg_length]; exact hw), fun _ _ _ => rfl,
      fun _ _ => rfl⟩
  intro e
  induction e with
  | zero =>
    intro w R N _ hm hp' hr n7 n8 _ _ n24 n25
    exact Reaches.mono (exit w R N (by simpa using hm) hp' hr n7 n8 n24 n25) (by omega)
  | succ e ih =>
    intro w R N hw hm hp' hr n7 n8 n10 n11 n24 n25
    by_cases hwm : m ≤ w
    · exact Reaches.mono (exit w R N hwm hp' hr n7 n8 n24 n25) (by omega)
    have t : N 25 < N 24 := by omega
    refine Reaches.mono (k := ((48 * m + 4) + (1 + ((8 * m + 2) + (2 + (e * (64 * m + 20) + 2))))) + 2)
      ?_ (by rw [Nat.add_mul, one_mul]; omega)
    apply i_nblt_t (I 1 rfl) t
    apply i_nconst (I 3 rfl)
    set N1 := Function.update N 26 0 with hN1
    have v1 : ∀ x, x ≠ 26 → N1 x = N x := fun x hx => Function.update_of_ne hx _ _
    refine Reaches.seq (passBody_spec hp D E m w hw hDE hD m 0 R N1 (by omega)
      (by rw [v1 7 (by omega), n7]) (by rw [v1 8 (by omega), n8]) (by rw [v1 10 (by omega), n10])
      (by rw [v1 11 (by omega), n11]) (by rw [v1 24 (by omega), n24])
      (by rw [v1 25 (by omega), n25]) (by rw [hN1, Function.update_self]))
      (k2 := 1 + ((8 * m + 2) + (2 + (e * (64 * m + 20) + 2)))) ?_ le_rfl
    rintro ⟨pc, R2, N2⟩ ⟨spc, sseg, sfr, s0, sN⟩
    simp only at spc sseg sfr s0 sN
    subst spc
    rw [add_zero, add_zero] at sseg
    have v2 : ∀ x, x ∉ [26, 27, 28, 29, 30, 31, 32, 33] → N2 x = N x := by
      intro x hx
      rw [sN x hx, v1 x (by intro h; apply hx; rw [h]; simp)]
    refine Reaches.mono (k := ((8 * m + 2) + (2 + (e * (64 * m + 20) + 2))) + 1) ?_ (by omega)
    apply i_nconst (h45.get 0 rfl)
    set N3 := Function.update N2 34 0 with hN3
    have v3 : ∀ x, x ∉ [26, 27, 28, 29, 30, 31, 32, 33, 34] → N3 x = N x := by
      intro x hx
      have x34 : x ≠ 34 := by intro h; apply hx; rw [h]; simp
      rw [hN3, Function.update_of_ne x34, v2 x]
      intro h; apply hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      omega
    refine Reaches.seq (copyBack_spec hc D E m hDE hD m 0 R2 N3 (by omega)
      (by rw [v3 7 (by simp), n7]) (by rw [v3 8 (by simp), n8]) (by rw [v3 10 (by simp), n10])
      (by rw [v3 11 (by simp), n11]) (by rw [v3 24 (by simp), n24])
      (by rw [hN3, Function.update_self])) (k2 := 2 + (e * (64 * m + 20) + 2)) ?_ le_rfl
    rintro ⟨pc, R4, N4⟩ ⟨spc, sc, sfr4, sN4⟩
    simp only at spc sc sfr4 sN4
    subst spc
    have v4 : ∀ x, x ∉ [26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] → N4 x = N x := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      rw [sN4 x (by simp [hx.2.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.2.2]),
        v3 x]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      omega
    have newD : seg R4 D m = pass w (seg R D m) := by
      rw [← sseg]
      unfold seg
      apply List.map_congr_left
      intro i hi
      have := List.mem_range.1 hi
      exact sc i (Nat.zero_le _) this
    refine Reaches.mono (k := (e * (64 * m + 20) + 2) + 2) ?_ (by omega)
    apply i_nadd (h54.get 0 rfl)
    set N5 := Function.update N4 25 (N4 25 + N4 25) with hN5
    have v5 : ∀ x, x ≠ 25 → N5 x = N4 x := fun x hx => Function.update_of_ne hx _ _
    have j5 : N5 7 < N5 8 := by
      rw [v5 7 (by omega), v5 8 (by omega), v4 7 (by simp), v4 8 (by simp)]; omega
    apply i_nblt_t (h54.get 1 rfl) j5
    have k25 : N5 25 = w + w := by
      rw [hN5, Function.update_self, v4 25 (by simp), n25]
    have hm' : m ≤ (w+w) * 2 ^ e := by
      have : (w+w) * 2 ^ e = w * 2 ^ (e+1) := by rw [pow_succ]; ring
      omega
    refine (ih (w+w) R4 N5 (by omega) hm' (newD ▸ (pass_perm _ _).trans hp')
      (newD ▸ pass_runs (by omega) _ hr)
      (by rw [v5 7 (by omega), v4 7 (by simp), n7]) (by rw [v5 8 (by omega), v4 8 (by simp), n8])
      (by rw [v5 10 (by omega), v4 10 (by simp), n10])
      (by rw [v5 11 (by omega), v4 11 (by simp), n11])
      (by rw [v5 24 (by omega), v4 24 (by simp), n24]) k25).seq (k2 := 0) ?_ le_rfl
    rintro st ⟨stpc, stp, sts, stfr, stN⟩
    apply Reaches.done
    refine ⟨stpc, stp, sts, ?_, ?_⟩
    · intro x hx hxr
      rw [stfr x hx hxr, sfr4 x (by omega) (by omega), sfr x hx (by omega)]
    · intro x hx
      rw [stN x hx]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      rw [v5 x hx.1, v4 x]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact hx.2

theorem sort_spec {A : Program} {s out : ℕ} (hA : At A s (sortCode s out))
    (D E m e : ℕ) (hDE : D + m ≤ E) (hD : 3 ≤ D) (he : m ≤ 2 ^ e)
    (R : ℕ → ℝ) (N : ℕ → ℕ) (n7 : N 7 = 0) (n8 : N 8 = 1) (n10 : N 10 = D) (n11 : N 11 = E)
    (n24 : N 24 = m) :
    Reaches A (e * (64 * m + 20) + 3) ⟨s, R, N⟩ (fun st => st.pc = out ∧
      (seg st.R D m).Perm (seg R D m) ∧ (seg st.R D m).Pairwise (· ≤ ·) ∧
      (∀ x, 3 ≤ x → (x < D ∨ E + m ≤ x ∨ (D + m ≤ x ∧ x < E)) → st.R x = R x) ∧
      Same [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] N st.N) := by
  have hI : A[s]? = some (.nconst 25 1) := by
    have := hA.get 0 (x := .nconst 25 1) rfl
    simpa using this
  apply i_nconst hI
  have v : ∀ x, x ≠ 25 → Function.update N 25 1 x = N x := fun x hx => Function.update_of_ne hx _ _
  refine (sort_loop hA D E m hDE hD (seg R D m) e 1 R _ one_pos (by simpa using he)
    (List.Perm.refl _) (runs_one _) (by rw [v 7 (by omega), n7]) (by rw [v 8 (by omega), n8])
    (by rw [v 10 (by omega), n10]) (by rw [v 11 (by omega), n11]) (by rw [v 24 (by omega), n24])
    (Function.update_self _ _ _)).seq (k2 := 0) ?_ le_rfl
  rintro st ⟨stpc, stp, sts, stfr, stN⟩
  apply Reaches.done
  refine ⟨stpc, stp, sts, stfr, ?_⟩
  intro x hx
  rw [stN x hx, v x (by intro h; apply hx; rw [h]; simp)]

end MinDilationTree.Sublinear.Dev.Sort
end

section
set_option autoImplicit false

namespace MinDilationTree.Sublinear.Dev.Lem27

open MatMulTimeLP MinDilationTree.Sublinear MinDilationTree.Sublinear.Supplement
open MinDilationTree.Sublinear.Dev.RAM MinDilationTree.Sublinear.Dev.Sort

/-! ## The program

Index registers: `N 7 = 0`, `N 8 = 1`, `N 1 = n`.
-/

/-- Count `n` into `N 1`, using the nonzero number `R β - R α` as unit (11 instructions). -/
def cnt (b α β : ℕ) (pos : Bool) (exit : ℕ) : List Instr :=
  [ .nconst 8 1,
    .rsub β β α,
    .rmul 0 0 β,
    .radd 0 0 α,
    .rblt (if pos then α else 0) (if pos then 0 else α) (b+6),
    .nblt 7 8 (b+9),
    .rsub 0 0 β,
    .nadd 1 1 8,
    .nblt 7 8 (b+4),
    .radd β β α,
    .nblt 7 8 exit ]

/-- Positions 0 .. 50. -/
def head : List Instr :=
  [ .rblt 1 3 7, .rblt 3 1 18, .rblt 2 4 29, .rblt 4 2 40,
    .rconst 4 1, .rconst 5 1, .halt ]
  ++ cnt 7 1 3 true 51 ++ cnt 18 1 3 false 51 ++ cnt 29 2 4 true 51 ++ cnt 40 2 4 false 51

/-- Positions 51 .. 65: `n²` and the bases of the arrays. -/
def bases : List Instr :=
  [ .nblt 3 1 53, .nblt 7 8 56, .nadd 2 2 1, .nadd 3 3 8, .nblt 7 8 51,
    .nadd 4 2 1,        -- 56
    .nconst 5 30,
    .nadd 4 4 5,        -- S
    .nadd 5 4 4,        -- 2S
    .nadd 6 5 5,        -- 4S
    .nadd 6 6 6,        -- 8S
    .nadd 9 6 6,        -- C = 16S
    .nadd 10 9 5,       -- D = 18S
    .nadd 11 10 4,      -- E = 19S
    .nadd 12 11 4 ]     -- F = 20S

/-- Positions 66 .. 79: copy the input to `C`. -/
def copyIn : List Instr :=
  [ .nadd 13 1 1, .nconst 14 22, .nadd 13 13 14, .nconst 14 1, .nadd 15 9 8,
    .nblt 14 13 73,     -- 71
    .nblt 7 8 80,
    .rload 0 14,        -- 73
    .rstore 15 0,
    .nadd 14 14 8,
    .nadd 15 15 8,
    .nblt 7 8 71,       -- 77
    .halt, .halt ]      -- 78 79 (unused)

/-- Positions 78 .. : all pairwise distances into `D`. -/
def dists : List Instr :=
  [ .nconst 16 0, .nadd 17 9 8, .nadd 20 10 7, .nconst 23 2,    -- 80 .. 83
    .nblt 16 1 86,      -- 84 : outer
    .nblt 7 8 111,      -- 85
    .nadd 18 16 8,      -- 86
    .nadd 19 17 23,     -- 87
    .nblt 18 1 90,      -- 88 : inner
    .nblt 7 8 108,      -- 89
    .nadd 21 17 8, .nadd 22 19 8,                    -- 90 91
    .rload 1 17, .rload 2 21, .rload 3 19, .rload 4 22,  -- 92 .. 95
    .rsub 1 1 3, .rsub 2 2 4, .rmul 1 1 1, .rmul 2 2 2, .radd 1 1 2, .rsqrt 1 1,  -- 96 .. 101
    .rstore 20 1, .nadd 20 20 8, .nadd 18 18 8, .nadd 19 19 23,   -- 102 .. 105
    .nblt 7 8 88,       -- 106
    .halt,              -- 107 (unused)
    .nadd 16 16 8, .nadd 17 17 23, .nblt 7 8 84,     -- 108 .. 110
    .nsub 24 20 10 ]    -- 111 : m

/-- Positions 168 .. : generate the scales from the sorted distances. -/
def scales : List Instr :=
  [ .nadd 37 9 1, .nadd 37 37 1, .nadd 37 37 8, .rload 5 37,       -- 168 .. 171 : Λ
    .rmul 6 5 5, .rmul 6 6 5, .rmul 6 6 5, .rmul 6 6 5, .rmul 6 6 5,  -- 172 .. 176
    .rmul 6 6 5, .rmul 6 6 5, .rmul 6 6 5, .rmul 6 6 5,               -- 177 .. 180
    .rconst 9 1, .rconst 8 0, .nadd 38 12 8,         -- 181 .. 183
    .nblt 7 24 187,     -- 184 : m > 0 ?
    .rconst 7 1,        -- 185
    .nblt 7 8 190,      -- 186
    .rload 1 10,        -- 187
    .rconst 2 2,        -- 188
    .rdiv 7 1 2,        -- 189
    .rstore 38 7, .nadd 38 38 8, .radd 8 8 9,        -- 190 .. 192
    .nconst 39 0,       -- 193
    .nblt 39 24 196,    -- 194 : loop
    .nblt 7 8 218,      -- 195
    .nadd 40 10 39,     -- 196
    .rload 1 40,        -- 197
    .rblt 1 7 216,      -- 198 : d < r ?
    .rmul 3 7 6,        -- 199
    .rblt 1 3 209,      -- 200 : d < r Λ^10 ?
    .rstore 38 1, .nadd 38 38 8, .radd 8 8 9,        -- 201 .. 203
    .rmul 7 5 1,                                     -- 204
    .rstore 38 7, .nadd 38 38 8, .radd 8 8 9,        -- 205 .. 207
    .nblt 7 8 216,      -- 208
    .rmul 7 5 7,        -- 209 : climb
    .rstore 38 7, .nadd 38 38 8, .radd 8 8 9,        -- 210 .. 212
    .rblt 1 7 216,      -- 213
    .nblt 7 8 209,      -- 214
    .halt,              -- 215 (unused)
    .nadd 39 39 8,      -- 216
    .nblt 7 8 194,      -- 217
    .rstore 12 8 ]      -- 218

/-- Positions 219 .. : copy the result to the output cells. -/
def output : List Instr :=
  [ .nadd 41 1 1, .nadd 41 41 8, .nadd 41 41 8, .nadd 42 12 7,     -- 219 .. 222
    .nblt 42 38 225,    -- 223
    .nblt 7 8 230,      -- 224
    .rload 0 42, .rstore 41 0, .nadd 41 41 8, .nadd 42 42 8,       -- 225 .. 228
    .nblt 7 8 223,      -- 229
    .halt ]             -- 230

noncomputable def prog : Program :=
  head ++ bases ++ copyIn ++ dists ++ sortCode 112 168 ++ scales ++ output

set_option maxRecDepth 20000 in
theorem prog_admissible : FewInnerTSP.Admissible prog := by
  show ∀ i ∈ prog, FewInnerTSP.InstrAdmissible i
  suffices h : prog.Forall FewInnerTSP.InstrAdmissible from
    fun i hi => List.forall_iff_forall_mem.1 h i hi
  simp only [prog, head, cnt, bases, copyIn, dists, sortCode, passBody, mergeLoop, copyBack,
    scales, output, List.append_assoc, List.cons_append, List.nil_append]
  simp only [List.forall_cons, List.Forall, FewInnerTSP.InstrAdmissible, true_and, and_true]
  repeat' apply And.intro
  all_goals first
    | trivial
    | exact ⟨1, Rat.cast_one.symm⟩
    | exact ⟨2, (Rat.cast_ofNat 2).symm⟩
    | exact ⟨0, Rat.cast_zero.symm⟩

section Blocks

theorem at_head : At prog 0 head := by
  intro k hk
  have : k < 51 := hk
  simp only [prog, List.append_assoc, zero_add]
  rw [List.getElem?_append_left hk]

theorem at_bases : At prog 51 bases := by
  intro k hk
  have : k < 15 := hk
  have e : prog = head ++ (bases ++ (copyIn ++ (dists ++ (sortCode 112 168 ++ (scales ++ output))))) := by
    simp only [prog, List.append_assoc]
  rw [e, List.getElem?_append_right (by show 51 ≤ 51 + k; omega)]
  have l : head.length = 51 := rfl
  rw [l, Nat.add_sub_cancel_left, List.getElem?_append_left hk]

theorem at_append (pre code post : List Instr) :
    At (pre ++ code ++ post) pre.length code := by
  intro k hk
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hk]

theorem at_copyIn : At prog 66 copyIn := by
  have h := at_append (head ++ bases) copyIn (dists ++ sortCode 112 168 ++ scales ++ output)
  have e : (head ++ bases) ++ copyIn ++ (dists ++ sortCode 112 168 ++ scales ++ output) = prog := by
    simp only [prog, List.append_assoc]
  rw [e] at h
  exact h

theorem at_dists : At prog 80 dists := by
  have h := at_append (head ++ bases ++ copyIn) dists (sortCode 112 168 ++ scales ++ output)
  have e : (head ++ bases ++ copyIn) ++ dists ++ (sortCode 112 168 ++ scales ++ output) = prog := by
    simp only [prog, List.append_assoc]
  have l : (head ++ bases ++ copyIn).length = 80 := rfl
  rw [e, l] at h
  exact h

theorem at_sort : At prog 112 (sortCode 112 168) := by
  have h := at_append (head ++ bases ++ copyIn ++ dists) (sortCode 112 168) (scales ++ output)
  have e : (head ++ bases ++ copyIn ++ dists) ++ sortCode 112 168 ++ (scales ++ output) = prog := by
    simp only [prog, List.append_assoc]
  have l : (head ++ bases ++ copyIn ++ dists).length = 112 := rfl
  rw [e, l] at h
  exact h

theorem at_scales : At prog 168 scales := by
  have h := at_append (head ++ bases ++ copyIn ++ dists ++ sortCode 112 168) scales output
  have e : (head ++ bases ++ copyIn ++ dists ++ sortCode 112 168) ++ scales ++ output = prog := by
    simp only [prog, List.append_assoc]
  have l : (head ++ bases ++ copyIn ++ dists ++ sortCode 112 168).length = 168 := rfl
  rw [e, l] at h
  exact h

theorem at_output : At prog 219 output := by
  have h := at_append (head ++ bases ++ copyIn ++ dists ++ sortCode 112 168 ++ scales) output []
  have l : (head ++ bases ++ copyIn ++ dists ++ sortCode 112 168 ++ scales).length = 219 := rfl
  have e : (head ++ bases ++ copyIn ++ dists ++ sortCode 112 168 ++ scales) ++ output ++ [] = prog := by
    rw [List.append_nil]; rfl
  rw [e, l] at h
  exact h

theorem getH {k : ℕ} {x : Instr} (h : head[k]? = some x) : prog[k]? = some x := by
  have := at_head.get k h
  rwa [zero_add] at this

end Blocks

/-! ## Phase 1: counting `n` -/

theorem cnt_loop {b α β : ℕ} {pos : Bool} {exit : ℕ} (hA : At prog b (cnt b α β pos exit))
    (u a : ℝ) (hu : if pos then 0 < u else u < 0) (hα : α ≠ 0) (hβ : β ≠ 0) :
    ∀ (d k : ℕ) (R : ℕ → ℝ) (N : ℕ → ℕ), R 0 = d * u + a → R α = a → R β = u →
      N 7 = 0 → N 8 = 1 → N 1 = k →
      Reaches prog (4 * d + 2) ⟨b+4, R, N⟩ (fun s => s.pc = b+9 ∧
        s.R = Function.update R 0 a ∧ s.N = Function.update N 1 (k+d)) := by
  have I : ∀ i {x : Instr}, (cnt b α β pos exit)[i]? = some x → prog[b+i]? = some x :=
    fun i _ h => hA.get i h
  have I4 : prog[b+4]? = some (.rblt (if pos then α else 0) (if pos then 0 else α) (b+6)) :=
    I 4 rfl
  intro d
  induction d with
  | zero =>
    intro k R N h0 h1 h2 n7 n8 n1
    have h0' : R 0 = a := by rw [h0]; simp
    have f : ¬ R (if pos then α else 0) < R (if pos then 0 else α) := by
      cases pos <;> simp [h0', h1]
    have j : N 7 < N 8 := by omega
    apply i_rblt_f I4 f
    apply i_nblt_t (I 5 rfl) j
    apply Reaches.done
    refine ⟨rfl, ?_, ?_⟩
    · exact (Function.update_eq_self_iff.2 h0'.symm).symm
    · rw [add_zero, ← n1, Function.update_eq_self]
  | succ d ih =>
    intro k R N h0 h1 h2 n7 n8 n1
    have t : R (if pos then α else 0) < R (if pos then 0 else α) := by
      have hd : (0:ℝ) < (d+1 : ℕ) := by positivity
      cases pos
      · simp only [Bool.false_eq_true, if_false] at hu ⊢
        rw [h0, h1]
        have := mul_neg_of_pos_of_neg hd hu
        linarith
      · simp only [if_true] at hu ⊢
        rw [h0, h1]
        have := mul_pos hd hu
        linarith
    have j : N 7 < N 8 := by omega
    refine Reaches.mono (k := (4 * d + 2) + 4) ?_ (by omega)
    apply i_rblt_t I4 t
    apply i_rsub (I 6 rfl)
    apply i_nadd (I 7 rfl)
    have j2 : Function.update N 1 (N 1 + N 8) 7 < Function.update N 1 (N 1 + N 8) 8 := by
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact j
    apply i_nblt_t (I 8 rfl) j2
    refine (ih (k+1) _ _ ?_ ?_ ?_ ?_ ?_ ?_).seq (k2 := 0) ?_ (by omega)
    · rw [Function.update_self, h0, h2]; push_cast; ring
    · rw [Function.update_of_ne hα]; exact h1
    · rw [Function.update_of_ne hβ]; exact h2
    · rw [Function.update_of_ne (by omega)]; exact n7
    · rw [Function.update_of_ne (by omega)]; exact n8
    · rw [Function.update_self, n1, n8]
    rintro s ⟨spc, sR, sN⟩
    apply Reaches.done
    refine ⟨spc, ?_, ?_⟩
    · rw [sR, Function.update_idem]
    · rw [sN, Function.update_idem]; congr 1; omega

theorem cnt_spec {b α β : ℕ} {pos : Bool} (hA : At prog b (cnt b α β pos 51))
    (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α ≠ β) (n : ℕ) (R : ℕ → ℝ) (hn : R 0 = n)
    (hu : if pos then R α < R β else R β < R α) :
    Reaches prog (4 * n + 10) ⟨b, R, fun _ => 0⟩ (fun s => s.pc = 51 ∧
      (∀ x, x ≠ 0 → s.R x = R x) ∧ s.N 1 = n ∧ s.N 7 = 0 ∧ s.N 8 = 1 ∧
      (∀ x, x ≠ 1 → x ≠ 8 → s.N x = 0)) := by
  have I : ∀ i {x : Instr}, (cnt b α β pos 51)[i]? = some x → prog[b+i]? = some x :=
    fun i _ h => hA.get i h
  set u := R β - R α with hudef
  set a := R α with hadef
  refine Reaches.mono (k := ((4 * n + 2) + 2) + 4) ?_ (by omega)
  have I0 : prog[b]? = some (.nconst 8 1) := by simpa using I 0 rfl
  apply i_nconst I0
  apply i_rsub (I 1 rfl)
  apply i_rmul (I 2 rfl)
  apply i_radd (I 3 rfl)
  set R1 := Function.update R β (R β - R α) with hR1
  set R2 := Function.update R1 0 (R1 0 * R1 β) with hR2
  set R3 := Function.update R2 0 (R2 0 + R2 α) with hR3
  have r30 : R3 0 = n * u + a := by
    rw [hR3, Function.update_self, hR2, Function.update_self, Function.update_of_ne hα, hR1,
      Function.update_of_ne (Ne.symm hβ), Function.update_self, Function.update_of_ne hαβ, hn]
  have r3α : R3 α = a := by
    rw [hR3, Function.update_of_ne hα, hR2, Function.update_of_ne hα, hR1,
      Function.update_of_ne hαβ]
  have r3β : R3 β = u := by
    rw [hR3, Function.update_of_ne hβ, hR2, Function.update_of_ne hβ, hR1, Function.update_self]
  set N0 := Function.update (fun _ : ℕ => 0) 8 1 with hN0
  have hu' : if pos then 0 < u else u < 0 := by
    cases pos
    · simp only [Bool.false_eq_true, if_false] at hu ⊢
      rw [hudef]; linarith
    · simp only [if_true] at hu ⊢
      rw [hudef]; linarith
  refine (cnt_loop hA u a hu' hα hβ n 0 R3 N0 r30 r3α r3β
    (by rw [hN0, Function.update_of_ne (by omega)]) (by rw [hN0, Function.update_self])
    (by rw [hN0, Function.update_of_ne (by omega)])).seq (k2 := 2) ?_ le_rfl
  rintro ⟨pc, R4, N4⟩ ⟨spc, sR, sN⟩
  simp only at spc sR sN
  subst spc sR sN
  apply i_radd (I 9 rfl)
  have n7 : Function.update N0 1 (0 + n) 7 = 0 := by
    rw [Function.update_of_ne (by omega), hN0, Function.update_of_ne (by omega)]
  have n8 : Function.update N0 1 (0 + n) 8 = 1 := by
    rw [Function.update_of_ne (by omega), hN0, Function.update_self]
  apply i_nblt_t (I 10 rfl) (by omega)
  apply Reaches.done
  refine ⟨rfl, ?_, ?_, n7, n8, ?_⟩
  · intro x hx
    simp only
    by_cases hxβ : x = β
    · subst hxβ
      rw [Function.update_self, Function.update_of_ne hx, Function.update_of_ne hα, r3β, r3α,
        hudef]
      ring
    · rw [Function.update_of_ne hxβ, Function.update_of_ne hx, hR3, Function.update_of_ne hx, hR2,
        Function.update_of_ne hx, hR1, Function.update_of_ne hxβ]
  · simp
  · intro x x1 x8
    simp only
    rw [Function.update_of_ne x1, hN0, Function.update_of_ne x8]

/-! ## Phase 2: bases -/

theorem bases_spec (n : ℕ) (R : ℕ → ℝ) (N : ℕ → ℕ) (n1 : N 1 = n) (n7 : N 7 = 0) (n8 : N 8 = 1)
    (n2 : N 2 = 0) (n3 : N 3 = 0) :
    Reaches prog (4 * n + 14) ⟨51, R, N⟩ (fun s => s.pc = 66 ∧ s.R = R ∧ s.N 1 = n ∧
      s.N 7 = 0 ∧ s.N 8 = 1 ∧ ∃ S, n * n + n + 30 = S ∧ s.N 4 = S ∧ s.N 9 = 16 * S ∧
      s.N 10 = 18 * S ∧ s.N 11 = 19 * S ∧ s.N 12 = 20 * S) := by
  have I : ∀ i {x : Instr}, bases[i]? = some x → prog[51+i]? = some x :=
    fun i _ h => at_bases.get i h
  have loop : ∀ (d c : ℕ) (N : ℕ → ℕ), c + d = n → N 1 = n → N 7 = 0 → N 8 = 1 → N 3 = c →
      N 2 = c * n →
      Reaches prog (4 * d + 2) ⟨51, R, N⟩ (fun s => s.pc = 56 ∧ s.R = R ∧ s.N 1 = n ∧
        s.N 7 = 0 ∧ s.N 8 = 1 ∧ s.N 2 = n * n) := by
    intro d
    induction d with
    | zero =>
      intro c N h n1 n7 n8 n3 n2
      have f : ¬ N 3 < N 1 := by omega
      apply i_nblt_f (I 0 rfl) f
      apply i_nblt_t (I 1 rfl) (by omega)
      apply Reaches.done
      have : c = n := by omega
      exact ⟨rfl, rfl, n1, n7, n8, by simp only; rw [n2, this]⟩
    | succ d ih =>
      intro c N h n1 n7 n8 n3 n2
      have t : N 3 < N 1 := by omega
      refine Reaches.mono (k := (4 * d + 2) + 4) ?_ (by omega)
      apply i_nblt_t (I 0 rfl) t
      apply i_nadd (I 2 rfl)
      apply i_nadd (I 3 rfl)
      apply i_nblt_t (I 4 rfl) (by simp [Function.update_apply, n7, n8])
      refine ih (c+1) _ (by omega) ?_ ?_ ?_ ?_ ?_
      · simp [Function.update_apply, n1]
      · simp [Function.update_apply, n7]
      · simp [Function.update_apply, n8]
      · simp [Function.update_apply, n3, n8]
      · simp [Function.update_apply, n2, n1]; ring
  refine (loop n 0 N (by omega) n1 n7 n8 n3 (by simpa using n2)).seq (k2 := 10) ?_ (by omega)
  rintro ⟨pc, R', N'⟩ ⟨spc, sR, m1, m7, m8, m2⟩
  simp only at spc sR m1 m7 m8 m2
  subst spc sR
  apply i_nadd (I 5 rfl)
  apply i_nconst (I 6 rfl)
  apply i_nadd (I 7 rfl)
  apply i_nadd (I 8 rfl)
  apply i_nadd (I 9 rfl)
  apply i_nadd (I 10 rfl)
  apply i_nadd (I 11 rfl)
  apply i_nadd (I 12 rfl)
  apply i_nadd (I 13 rfl)
  apply i_nadd (I 14 rfl)
  apply Reaches.done
  refine ⟨rfl, rfl, ?_, ?_, ?_, n * n + n + 30, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Function.update_apply, m1, m2, m7, m8] <;> omega

/-! ## Phase 3: copying the input -/

theorem copyIn_spec (n C : ℕ) (R : ℕ → ℝ) (N : ℕ → ℕ) (n1 : N 1 = n) (n7 : N 7 = 0)
    (n8 : N 8 = 1) (n9 : N 9 = C) (hC : 2 * n + 23 ≤ C) :
    Reaches prog (6 * (2 * n + 22) + 8) ⟨66, R, N⟩ (fun s => s.pc = 80 ∧
      (∀ t, 1 ≤ t → t < 2 * n + 22 → s.R (C + t) = R t) ∧
      Same [13, 14, 15] N s.N) := by
  have I : ∀ i {x : Instr}, copyIn[i]? = some x → prog[66+i]? = some x :=
    fun i _ h => at_copyIn.get i h
  set L := 2 * n + 22 with hL
  have loop : ∀ (d t : ℕ) (R' : ℕ → ℝ) (N' : ℕ → ℕ), t + d = L → 1 ≤ t →
      N' 7 = 0 → N' 8 = 1 → N' 13 = L → N' 14 = t → N' 15 = C + t →
      (∀ x, 1 ≤ x → x < L → R' x = R x) → (∀ x, 1 ≤ x → x < t → R' (C+x) = R x) →
      Reaches prog (6 * d + 2) ⟨71, R', N'⟩ (fun s => s.pc = 80 ∧
        (∀ x, 1 ≤ x → x < L → s.R (C + x) = R x) ∧ Same [14, 15] N' s.N) := by
    intro d
    induction d with
    | zero =>
      intro t R' N' h ht m7 m8 m13 m14 m15 hlow hcp
      have f : ¬ N' 14 < N' 13 := by omega
      apply i_nblt_f (I 5 rfl) f
      apply i_nblt_t (I 6 rfl) (by omega)
      apply Reaches.done
      exact ⟨rfl, fun x x1 x2 => hcp x x1 (by omega), fun _ _ => rfl⟩
    | succ d ih =>
      intro t R' N' h ht m7 m8 m13 m14 m15 hlow hcp
      have tt : N' 14 < N' 13 := by omega
      refine Reaches.mono (k := (6 * d + 2) + 6) ?_ (by omega)
      apply i_nblt_t (I 5 rfl) tt
      apply i_rload (I 7 rfl)
      apply i_rstore (I 8 rfl)
      apply i_nadd (I 9 rfl)
      apply i_nadd (I 10 rfl)
      apply i_nblt_t (I 11 rfl) (by simp [Function.update_apply, m7, m8])
      have v : R' (N' 14) = R t := by rw [m14]; exact hlow t ht (by omega)
      have eR : Function.update (Function.update R' 0 (R' (N' 14))) (N' 15)
          (Function.update R' 0 (R' (N' 14)) 0) =
          Function.update (Function.update R' 0 (R t)) (C+t) (R t) := by
        rw [Function.update_self, v, m15]
      rw [eR]
      refine (ih (t+1) _ _ (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_).seq (k2 := 0) ?_ (by omega)
      · simp [Function.update_apply, m7]
      · simp [Function.update_apply, m8]
      · simp [Function.update_apply, m13]
      · simp [Function.update_apply, m14, m8]
      · simp [Function.update_apply, m15, m8]; omega
      · intro x x1 x2
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hlow x x1 x2
      · intro x x1 x2
        rcases Nat.lt_succ_iff_lt_or_eq.1 x2 with h' | h'
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hcp x x1 h'
        · rw [h', Function.update_self]
      rintro s ⟨spc, sc, sN⟩
      apply Reaches.done
      refine ⟨spc, sc, fun x hx => ?_⟩
      have h14 : x ≠ 14 := by intro h; apply hx; rw [h]; simp
      have h15 : x ≠ 15 := by intro h; apply hx; rw [h]; simp
      rw [sN x hx, Function.update_of_ne h15, Function.update_of_ne h14]
  refine Reaches.mono (k := (6 * (L - 1) + 2) + 5) ?_ (by omega)
  apply i_nadd (I 0 rfl)
  apply i_nconst (I 1 rfl)
  apply i_nadd (I 2 rfl)
  apply i_nconst (I 3 rfl)
  apply i_nadd (I 4 rfl)
  refine (loop (L - 1) 1 R _ (by omega) le_rfl ?_ ?_ ?_ ?_ ?_ (fun _ _ _ => rfl)
    (fun x x1 x2 => by omega)).seq (k2 := 0) ?_ (by omega)
  · simp [Function.update_apply, n7]
  · simp [Function.update_apply, n8]
  · simp [Function.update_apply, n1]; omega
  · simp [Function.update_apply]
  · simp [Function.update_apply, n8, n9]
  rintro s ⟨spc, sc, sN⟩
  apply Reaches.done
  refine ⟨spc, sc, fun x hx => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  rw [sN x (by simp [hx.2.1, hx.2.2])]
  simp [Function.update_apply, hx.1, hx.2.1, hx.2.2]

/-! ## Phase 4: the distances -/

noncomputable def dst (X Y : ℕ → ℝ) (a b : ℕ) : ℝ :=
  Real.sqrt ((X a - X b) * (X a - X b) + (Y a - Y b) * (Y a - Y b))

/-- The distances from point `a` to the points `b ≥ from`. -/
noncomputable def row (X Y : ℕ → ℝ) (n a b : ℕ) : List ℝ :=
  (List.range (n - b)).map fun i => dst X Y a (b + i)

noncomputable def tri (X Y : ℕ → ℝ) (n a : ℕ) : List ℝ :=
  (List.range (n - a)).flatMap fun i => row X Y n (a + i) (a + i + 1)

theorem row_succ (X Y : ℕ → ℝ) {n a b : ℕ} (h : b < n) :
    row X Y n a b = dst X Y a b :: row X Y n a (b+1) := by
  unfold row
  have : n - b = (n - (b+1)) + 1 := by omega
  rw [this, List.range_succ_eq_map, List.map_cons, List.map_map, add_zero]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, Nat.succ_eq_add_one]
  congr 1; omega

theorem tri_succ (X Y : ℕ → ℝ) {n a : ℕ} (h : a < n) :
    tri X Y n a = row X Y n a (a+1) ++ tri X Y n (a+1) := by
  unfold tri
  have : n - a = (n - (a+1)) + 1 := by omega
  rw [this, List.range_succ_eq_map, List.flatMap_cons, add_zero, List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro i _
  simp only [Nat.succ_eq_add_one]
  congr 1 <;> omega

theorem mem_tri (X Y : ℕ → ℝ) (n : ℕ) (d : ℝ) :
    d ∈ tri X Y n 0 ↔ ∃ a b, a < b ∧ b < n ∧ d = dst X Y a b := by
  unfold tri row
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, zero_add, Nat.sub_zero]
  constructor
  · rintro ⟨a, ha, i, hi, rfl⟩
    exact ⟨a, a+1+i, by omega, by omega, rfl⟩
  · rintro ⟨a, b, hab, hb, rfl⟩
    refine ⟨a, by omega, b - (a+1), by omega, ?_⟩
    congr 1; omega

theorem tri_length_le (X Y : ℕ → ℝ) (n a : ℕ) : (tri X Y n a).length ≤ (n - a) * n := by
  unfold tri
  rw [List.length_flatMap]
  have : ∀ x ∈ (List.range (n - a)).map (fun i => (row X Y n (a+i) (a+i+1)).length), x ≤ n := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    simp [row]
  have h := List.sum_le_card_nsmul _ n this
  simpa using h

theorem dists_spec (n C D : ℕ) (X Y : ℕ → ℝ) (hCD : C + 2 * n + 2 ≤ D) (hC : 5 ≤ C)
    (R : ℕ → ℝ) (N : ℕ → ℕ) (n1 : N 1 = n) (n7 : N 7 = 0) (n8 : N 8 = 1) (n9 : N 9 = C)
    (n10 : N 10 = D) (hX : ∀ a < n, R (C + 1 + 2 * a) = X a)
    (hY : ∀ a < n, R (C + 2 + 2 * a) = Y a) :
    Reaches prog (n * (20 * n + 10) + 8) ⟨80, R, N⟩ (fun s => s.pc = 112 ∧
      s.N 24 = (tri X Y n 0).length ∧
      seg s.R D (tri X Y n 0).length = tri X Y n 0 ∧
      (∀ x, 5 ≤ x → x < D → s.R x = R x) ∧
      Same [16, 17, 18, 19, 20, 21, 22, 23, 24] N s.N) := by
  have I : ∀ i {x : Instr}, dists[i]? = some x → prog[80+i]? = some x :=
    fun i _ h => at_dists.get i h
  -- inner loop
  have inner : ∀ (d a b k : ℕ) (R' : ℕ → ℝ) (N' : ℕ → ℕ), b + d = n → a < n → a < b →
      N' 1 = n → N' 7 = 0 → N' 8 = 1 → N' 17 = C + 1 + 2 * a → N' 18 = b →
      N' 19 = C + 1 + 2 * b → N' 20 = D + k → N' 23 = 2 →
      (∀ x, 5 ≤ x → x < D → R' x = R x) →
      Reaches prog (18 * d + 2) ⟨88, R', N'⟩ (fun s => s.pc = 108 ∧
        seg s.R (D+k) d = row X Y n a b ∧ s.N 20 = D + k + d ∧
        (∀ x, 5 ≤ x → (x < D + k ∨ D + k + d ≤ x) → s.R x = R' x) ∧
        Same [18, 19, 20, 21, 22] N' s.N) := by
    intro d
    induction d with
    | zero =>
      intro a b k R' N' h ha hab m1 m7 m8 m17 m18 m19 m20 m23 hfr
      have f : ¬ N' 18 < N' 1 := by omega
      apply i_nblt_f (I 8 rfl) f
      apply i_nblt_t (I 9 rfl) (by omega)
      apply Reaches.done
      refine ⟨rfl, ?_, by simpa using m20, fun _ _ _ => rfl, fun _ _ => rfl⟩
      have : n - b = 0 := by omega
      simp [seg, row, this]
    | succ d ih =>
      intro a b k R' N' h ha hab m1 m7 m8 m17 m18 m19 m20 m23 hfr
      have hbn : b < n := by omega
      have t : N' 18 < N' 1 := by omega
      refine Reaches.mono (k := (18 * d + 2) + 18) ?_ (by omega)
      apply i_nblt_t (I 8 rfl) t
      apply i_nadd (I 10 rfl)
      apply i_nadd (I 11 rfl)
      apply i_rload (I 12 rfl)
      apply i_rload (I 13 rfl)
      apply i_rload (I 14 rfl)
      apply i_rload (I 15 rfl)
      apply i_rsub (I 16 rfl)
      apply i_rsub (I 17 rfl)
      apply i_rmul (I 18 rfl)
      apply i_rmul (I 19 rfl)
      apply i_radd (I 20 rfl)
      apply i_rsqrt (I 21 rfl)
      apply i_rstore (I 22 rfl)
      apply i_nadd (I 23 rfl)
      apply i_nadd (I 24 rfl)
      apply i_nadd (I 25 rfl)
      apply i_nblt_t (I 26 rfl) (by simp [Function.update_apply, m7, m8])
      have xa : R' (C+1+2*a) = X a := by rw [hfr _ (by omega) (by omega), hX a ha]
      have xb : R' (C+1+2*b) = X b := by rw [hfr _ (by omega) (by omega), hX b hbn]
      have ya : R' (C+1+2*a+1) = Y a := by
        have e : C+1+2*a+1 = C+2+2*a := by omega
        rw [e, hfr _ (by omega) (by omega), hY a ha]
      have yb : R' (C+1+2*b+1) = Y b := by
        have e : C+1+2*b+1 = C+2+2*b := by omega
        rw [e, hfr _ (by omega) (by omega), hY b hbn]
      generalize hRR : Function.update (β := fun _ : ℕ => ℝ) _ _ _ = R2
      have hv : R2 = Function.update (Function.update (Function.update (Function.update
          (Function.update R' 1 (dst X Y a b)) 2 ((Y a - Y b) * (Y a - Y b))) 3 (X b)) 4 (Y b))
          (D+k) (dst X Y a b) := by
        rw [← hRR]
        funext x
        have e1 : C + 1 + 2 * a ≠ 1 := by omega
        have e2 : C + 1 + 2 * a + 1 ≠ 1 := by omega
        have e3 : C + 1 + 2 * b ≠ 1 := by omega
        have e4 : C + 1 + 2 * b ≠ 2 := by omega
        have e5 : C + 1 + 2 * b + 1 ≠ 1 := by omega
        have e6 : C + 1 + 2 * b + 1 ≠ 2 := by omega
        have e7 : C + 1 + 2 * b + 1 ≠ 3 := by omega
        have e8 : D + k ≠ 1 := by omega
        have e9 : D + k ≠ 2 := by omega
        have e10 : D + k ≠ 3 := by omega
        have e11 : D + k ≠ 4 := by omega
        simp only [Function.update_apply, m17, m19, m20, m8, if_neg e1, if_neg e2, if_neg e3,
          if_neg e4, if_neg e5, if_neg e6, if_neg e7, if_true, reduceIte, Nat.reduceEqDiff,
          if_neg (show (21:ℕ) ≠ 22 by omega), if_neg (show (17:ℕ) ≠ 21 by omega),
          if_neg (show (17:ℕ) ≠ 22 by omega), if_neg (show (19:ℕ) ≠ 21 by omega),
          if_neg (show (19:ℕ) ≠ 22 by omega), if_neg (show (20:ℕ) ≠ 21 by omega),
          if_neg (show (20:ℕ) ≠ 22 by omega), if_neg (show (8:ℕ) ≠ 21 by omega),
          if_neg (show (8:ℕ) ≠ 22 by omega), if_pos (show (21:ℕ) = 21 from rfl), xa, xb, ya, yb,
          dst]
        split_ifs <;> first | rfl | (exfalso; omega)
      rw [hv]
      refine (ih a (b+1) (k+1) _ _ (by omega) ha (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).seq
        (k2 := 0) ?_ (by omega)
      · simp [Function.update_apply, m1]
      · simp [Function.update_apply, m7]
      · simp [Function.update_apply, m8]
      · simp [Function.update_apply, m17]
      · simp [Function.update_apply, m18, m8]
      · simp [Function.update_apply, m19, m23]; omega
      · simp [Function.update_apply, m20, m8]; omega
      · simp [Function.update_apply, m23]
      · intro x x5 xD
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        exact hfr x x5 xD
      rintro s ⟨spc, ss, s20, sfr, sN⟩
      apply Reaches.done
      refine ⟨spc, ?_, by omega, ?_, ?_⟩
      · rw [seg_succ, row_succ X Y hbn]
        congr 1
        · rw [sfr (D+k) (by omega) (Or.inl (by omega)), Function.update_self]
      · intro x x5 hx
        rw [sfr x x5 (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
        rw [sN x (by simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2])]
        simp [Function.update_apply, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2]
  have outer : ∀ (d a k : ℕ) (R' : ℕ → ℝ) (N' : ℕ → ℕ), a + d = n →
      N' 1 = n → N' 7 = 0 → N' 8 = 1 → N' 10 = D → N' 16 = a → N' 17 = C + 1 + 2 * a →
      N' 20 = D + k → N' 23 = 2 → (∀ x, 5 ≤ x → x < D → R' x = R x) →
      Reaches prog (d * (18 * n + 10) + 3) ⟨84, R', N'⟩ (fun s => s.pc = 112 ∧
        seg s.R (D+k) (tri X Y n a).length = tri X Y n a ∧
        s.N 24 = k + (tri X Y n a).length ∧
        (∀ x, 5 ≤ x → x < D + k → s.R x = R' x) ∧
        Same [16, 17, 18, 19, 20, 21, 22, 24] N' s.N) := by
    intro d
    induction d with
    | zero =>
      intro a k R' N' h m1 m7 m8 m10 m16 m17 m20 m23 hfr
      have f : ¬ N' 16 < N' 1 := by omega
      have e : tri X Y n a = [] := by
        have : n - a = 0 := by omega
        simp [tri, this]
      refine Reaches.mono (k := 3) ?_ (by omega)
      apply i_nblt_f (I 4 rfl) f
      apply i_nblt_t (I 5 rfl) (by omega)
      apply i_nsub (I 31 rfl)
      apply Reaches.done
      refine ⟨rfl, by rw [e]; rfl, ?_, fun _ _ _ => rfl, fun x hx => ?_⟩
      · rw [e]
        simp only [Function.update_self, List.length_nil, add_zero]
        omega
      · have : x ≠ 24 := by intro h; apply hx; rw [h]; simp
        exact Function.update_of_ne this _ _
    | succ d ih =>
      intro a k R' N' h m1 m7 m8 m10 m16 m17 m20 m23 hfr
      have han : a < n := by omega
      have t : N' 16 < N' 1 := by omega
      refine Reaches.mono (k := ((18 * (n - (a+1)) + 2) + (d * (18 * n + 10) + 3 + 1 + 1 + 1)) + 1 + 1 + 1) ?_
        (by rw [Nat.add_mul, one_mul]; omega)
      apply i_nblt_t (I 4 rfl) t
      apply i_nadd (I 6 rfl)
      apply i_nadd (I 7 rfl)
      refine (inner (n - (a+1)) a (a+1) k R' _ (by omega) han (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        hfr).seq (k2 := d * (18 * n + 10) + 3 + 1 + 1 + 1) ?_ le_rfl
      · simp [Function.update_apply, m1]
      · simp [Function.update_apply, m7]
      · simp [Function.update_apply, m8]
      · simp [Function.update_apply, m17]
      · simp [Function.update_apply, m16, m8]
      · simp [Function.update_apply, m17, m23]; omega
      · simp [Function.update_apply, m20]
      · simp [Function.update_apply, m23]
      rintro ⟨pc, R2, N2⟩ ⟨spc, ss, s20, sfr, sN⟩
      simp only at spc ss s20 sfr sN
      subst spc
      have v : ∀ x, x ∉ [18, 19, 20, 21, 22] → N2 x = N' x := by
        intro x hx
        have h18 : x ≠ 18 := by intro h; apply hx; rw [h]; simp
        have h19 : x ≠ 19 := by intro h; apply hx; rw [h]; simp
        rw [sN x hx, Function.update_of_ne h19, Function.update_of_ne h18]
      apply i_nadd (I 28 rfl)
      apply i_nadd (I 29 rfl)
      apply i_nblt_t (I 30 rfl) (by
        simp [Function.update_apply, v 7 (by simp), v 8 (by simp), m7, m8])
      have rl : (row X Y n a (a+1)).length = n - (a+1) := by simp [row]
      refine (ih (a+1) (k + (n - (a+1))) R2 _ (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).seq
        (k2 := 0) ?_ (by omega)
      · simp [Function.update_apply, v 1 (by simp), m1]
      · simp [Function.update_apply, v 7 (by simp), m7]
      · simp [Function.update_apply, v 8 (by simp), m8]
      · simp [Function.update_apply, v 10 (by simp), m10]
      · simp [Function.update_apply, v 16 (by simp), v 8 (by simp), m16, m8]
      · simp [Function.update_apply, v 17 (by simp), v 23 (by simp), m17, m23]; omega
      · simp [Function.update_apply, s20]; omega
      · simp [Function.update_apply, v 23 (by simp), m23]
      · intro x x5 xD
        rw [sfr x x5 (Or.inl (by omega))]
        exact hfr x x5 xD
      rintro s ⟨spc, ss', s24, sfr', sN'⟩
      apply Reaches.done
      have len : (tri X Y n a).length = (n - (a+1)) + (tri X Y n (a+1)).length := by
        rw [tri_succ X Y han, List.length_append, rl]
      refine ⟨spc, ?_, by omega, ?_, ?_⟩
      · rw [len, seg_add, tri_succ X Y han]
        congr 1
        · rw [← ss]
          exact seg_congr fun x x1 x2 => sfr' x (by omega) (by omega)
        · rw [add_assoc]; exact ss'
      · intro x x5 hx
        rw [sfr' x x5 (by omega), sfr x x5 (Or.inl hx)]
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
        obtain ⟨h16, h17, h18, h19, h20, h21, h22, h24⟩ := hx
        rw [sN' x (by simp [h16, h17, h18, h19, h20, h21, h22, h24])]
        simp only [Function.update_apply, if_neg h17, if_neg h16]
        exact v x (by simp [h18, h19, h20, h21, h22])
  have e : n * (20 * n + 10) + 8 ≥ (n * (18 * n + 10) + 3) + 4 := by
    have : n * (18 * n + 10) ≤ n * (20 * n + 10) := Nat.mul_le_mul_left _ (by omega)
    omega
  refine Reaches.mono (k := (n * (18 * n + 10) + 3) + 4) ?_ e
  apply i_nconst (I 0 rfl)
  apply i_nadd (I 1 rfl)
  apply i_nadd (I 2 rfl)
  apply i_nconst (I 3 rfl)
  refine (outer n 0 0 R _ (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ => rfl)).seq
    (k2 := 0) ?_ (by omega)
  · simp [Function.update_apply, n1]
  · simp [Function.update_apply, n7]
  · simp [Function.update_apply, n8]
  · simp [Function.update_apply, n10]
  · simp [Function.update_apply]
  · simp [Function.update_apply, n8, n9]
  · simp [Function.update_apply, n10, n7]
  · simp [Function.update_apply]
  rintro s ⟨spc, ss, s24, sfr, sN⟩
  apply Reaches.done
  rw [add_zero] at ss
  refine ⟨spc, by omega, ss, fun x x5 xD => sfr x x5 (by omega), ?_⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  obtain ⟨h16, h17, h18, h19, h20, h21, h22, h23, h24⟩ := hx
  rw [sN x (by simp [h16, h17, h18, h19, h20, h21, h22, h24])]
  simp only [Function.update_apply, if_neg h23, if_neg h20, if_neg h17, if_neg h16]

/-! ## Phase 5: the scales -/

def Ratio (Λ : ℝ) (l : List ℝ) : Prop :=
  ∀ i, 1 ≤ i → i < l.length →
    l.getD i 0 / l.getD (i-1) 0 = Λ ∨ Λ ^ 10 ≤ l.getD i 0 / l.getD (i-1) 0

def Cov (Λ : ℝ) (l : List ℝ) (d : ℝ) : Prop :=
  ∃ i, 1 ≤ i ∧ i < l.length ∧ l.getD (i-1) 0 ≤ d ∧ d < l.getD i 0 ∧
    l.getD i 0 = Λ * l.getD (i-1) 0

/-- The list of scales `l` ends in `r` and has the shape of a compressed sequence. -/
structure Good (Λ r0 : ℝ) (l : List ℝ) (r : ℝ) : Prop where
  last : ∃ pre, l = pre ++ [r]
  head : l.getD 0 0 = r0
  rpos : 0 < r
  ratio : Ratio Λ l

theorem getD_snoc_lt (l : List ℝ) (x : ℝ) {i : ℕ} (h : i < l.length) :
    (l ++ [x]).getD i 0 = l.getD i 0 := by
  rw [List.getD_append _ _ _ _ h]

theorem getD_snoc_eq (l : List ℝ) (x : ℝ) : (l ++ [x]).getD l.length 0 = x := by
  rw [List.getD_append_right _ _ _ _ le_rfl]
  simp

theorem getD_last {l pre : List ℝ} {r : ℝ} (h : l = pre ++ [r]) :
    l.getD (l.length - 1) 0 = r := by
  subst h
  have : (pre ++ [r]).length - 1 = pre.length := by simp
  rw [this, getD_snoc_eq]

theorem Good.len {Λ r0 r : ℝ} {l : List ℝ} (h : Good Λ r0 l r) : 1 ≤ l.length := by
  obtain ⟨pre, e⟩ := h.last
  rw [e]; simp

theorem Good.snoc {Λ r0 r x : ℝ} {l : List ℝ} (h : Good Λ r0 l r) (hx : 0 < x)
    (hq : x / r = Λ ∨ Λ ^ 10 ≤ x / r) : Good Λ r0 (l ++ [x]) x where
  last := ⟨l, rfl⟩
  head := by rw [getD_snoc_lt _ _ h.len]; exact h.head
  rpos := hx
  ratio := by
    intro i i1 hi
    rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | h'
    · rw [getD_snoc_lt _ _ h', getD_snoc_lt _ _ (by omega)]
      exact h.ratio i i1 h'
    · obtain ⟨pre, e⟩ := h.last
      rw [h', getD_snoc_eq, getD_snoc_lt _ _ (by have := h.len; omega), getD_last e]
      exact hq

theorem Cov.snoc {Λ d x : ℝ} {l : List ℝ} (h : Cov Λ l d) : Cov Λ (l ++ [x]) d := by
  obtain ⟨i, i1, hi, a, b, c⟩ := h
  refine ⟨i, i1, by rw [List.length_append]; omega, ?_, ?_, ?_⟩
  · rwa [getD_snoc_lt _ _ (by omega)]
  · rwa [getD_snoc_lt _ _ hi]
  · rwa [getD_snoc_lt _ _ hi, getD_snoc_lt _ _ (by omega)]

theorem Cov.new {Λ r0 r d : ℝ} {l : List ℝ} (h : Good Λ r0 l r) (h1 : r ≤ d) (h2 : d < Λ * r) :
    Cov Λ (l ++ [Λ * r]) d := by
  obtain ⟨pre, e⟩ := h.last
  have hl := h.len
  refine ⟨l.length, hl, by simp, ?_, ?_, ?_⟩
  · rw [getD_snoc_lt _ _ (by omega), getD_last e]; exact h1
  · rw [getD_snoc_eq]; exact h2
  · rw [getD_snoc_eq, getD_snoc_lt _ _ (by omega), getD_last e]

/-- The last block is a `Λ`-block containing `d`. -/
def LastCov (Λ : ℝ) (l : List ℝ) (r d : ℝ) : Prop := r / Λ ≤ d ∧ d < r ∧ Cov Λ l d ∧
  ∀ d', d ≤ d' → d' < r → Cov Λ l d'

theorem LastCov.new {Λ r0 r d : ℝ} {l : List ℝ} (hΛ : 0 < Λ) (h : Good Λ r0 l r) (h1 : r ≤ d)
    (h2 : d < Λ * r) : LastCov Λ (l ++ [Λ * r]) (Λ * r) d := by
  refine ⟨?_, h2, Cov.new h h1 h2, fun d' a b => Cov.new h (le_trans h1 a) b⟩
  rw [mul_div_cancel_left₀ _ hΛ.ne']; exact h1

/-- Registers of the scale phase. -/
structure SReg (Λ : ℝ) (F : ℕ) (l : List ℝ) (r : ℝ) (R : ℕ → ℝ) (N : ℕ → ℕ) : Prop where
  r5 : R 5 = Λ
  r6 : R 6 = Λ ^ 10
  r7 : R 7 = r
  r8 : R 8 = l.length
  r9 : R 9 = 1
  store : seg R (F+1) l.length = l
  n7 : N 7 = 0
  n8 : N 8 = 1
  n38 : N 38 = F + 1 + l.length

/-- Store `x`, which sits in register `s`, at the end of the list (3 instructions). -/
theorem push_spec {Λ r x : ℝ} {F pc s k : ℕ} {l : List ℝ} {R : ℕ → ℝ} {N : ℕ → ℕ}
    {Q : State → Prop} (hF : 10 ≤ F) (h : SReg Λ F l r R N) (hs : R s = x)
    (I1 : prog[pc]? = some (.rstore 38 s)) (I2 : prog[pc+1]? = some (.nadd 38 38 8))
    (I3 : prog[pc+1+1]? = some (.radd 8 8 9))
    (hk : ∀ R' N', SReg Λ F (l ++ [x]) r R' N' → (∀ y, y ≠ 8 → y < F → R' y = R y) →
      (∀ y, y ≠ 38 → N' y = N y) → Reaches prog k ⟨pc+1+1+1, R', N'⟩ Q) :
    Reaches prog (k+1+1+1) ⟨pc, R, N⟩ Q := by
  apply i_rstore I1
  apply i_nadd I2
  apply i_radd I3
  have e38 : N 38 = F + 1 + l.length := h.n38
  refine hk _ _ ?_ ?_ ?_
  · have v : ∀ y, y ≠ 8 → y < F →
        Function.update (Function.update R (N 38) (R s)) 8
          (Function.update R (N 38) (R s) 8 + Function.update R (N 38) (R s) 9) y = R y := by
      intro y y8 yF
      rw [Function.update_of_ne y8, Function.update_of_ne (by omega)]
    constructor
    · rw [v 5 (by omega) (by omega)]; exact h.r5
    · rw [v 6 (by omega) (by omega)]; exact h.r6
    · rw [v 7 (by omega) (by omega)]; exact h.r7
    · rw [Function.update_self, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        h.r8, h.r9, List.length_append]
      simp
    · rw [v 9 (by omega) (by omega)]; exact h.r9
    · rw [List.length_append, List.length_singleton, seg_add]
      congr 1
      · conv_rhs => rw [← h.store]
        apply seg_congr
        intro y y1 y2
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      · have : seg (Function.update (Function.update R (N 38) (R s)) 8
            (Function.update R (N 38) (R s) 8 + Function.update R (N 38) (R s) 9))
            (F+1+l.length) 1 = [x] := by
          unfold seg
          rw [List.range_one, List.map_singleton, add_zero, Function.update_of_ne (by omega), e38,
            Function.update_self, hs]
        exact this
    · rw [Function.update_of_ne (by omega)]; exact h.n7
    · rw [Function.update_of_ne (by omega)]; exact h.n8
    · rw [Function.update_self, h.n8, h.n38, List.length_append, List.length_singleton]
      omega
  · intro y y8 yF
    rw [Function.update_of_ne y8, Function.update_of_ne (by omega)]
  · intro y y38
    rw [Function.update_of_ne y38]

theorem SReg.setr {Λ r r' : ℝ} {F : ℕ} {l : List ℝ} {R : ℕ → ℝ} {N : ℕ → ℕ} (hF : 10 ≤ F)
    (h : SReg Λ F l r R N) : SReg Λ F l r' (Function.update R 7 r') N where
  r5 := by rw [Function.update_of_ne (by omega)]; exact h.r5
  r6 := by rw [Function.update_of_ne (by omega)]; exact h.r6
  r7 := Function.update_self _ _ _
  r8 := by rw [Function.update_of_ne (by omega)]; exact h.r8
  r9 := by rw [Function.update_of_ne (by omega)]; exact h.r9
  store := by
    conv_rhs => rw [← h.store]
    apply seg_congr
    intro y y1 y2
    rw [Function.update_of_ne (by omega)]
  n7 := h.n7
  n8 := h.n8
  n38 := h.n38

theorem SReg.setR {Λ r v : ℝ} {F i : ℕ} {l : List ℝ} {R : ℕ → ℝ} {N : ℕ → ℕ} (hF : 10 ≤ F)
    (h : SReg Λ F l r R N) (hi : i < 5) : SReg Λ F l r (Function.update R i v) N where
  r5 := by rw [Function.update_of_ne (by omega)]; exact h.r5
  r6 := by rw [Function.update_of_ne (by omega)]; exact h.r6
  r7 := by rw [Function.update_of_ne (by omega)]; exact h.r7
  r8 := by rw [Function.update_of_ne (by omega)]; exact h.r8
  r9 := by rw [Function.update_of_ne (by omega)]; exact h.r9
  store := by
    conv_rhs => rw [← h.store]
    apply seg_congr
    intro y y1 y2
    rw [Function.update_of_ne (by omega)]
  n7 := h.n7
  n8 := h.n8
  n38 := h.n38

theorem SReg.setN {Λ r : ℝ} {F i v : ℕ} {l : List ℝ} {R : ℕ → ℝ} {N : ℕ → ℕ}
    (h : SReg Λ F l r R N) (h7 : i ≠ 7) (h8 : i ≠ 8) (h38 : i ≠ 38) :
    SReg Λ F l r R (Function.update N i v) where
  r5 := h.r5
  r6 := h.r6
  r7 := h.r7
  r8 := h.r8
  r9 := h.r9
  store := h.store
  n7 := by rw [Function.update_of_ne h7.symm]; exact h.n7
  n8 := by rw [Function.update_of_ne h8.symm]; exact h.n8
  n38 := by rw [Function.update_of_ne h38.symm]; exact h.n38

theorem IS {i : ℕ} {x : Instr} (h : scales[i]? = some x) : prog[168+i]? = some x :=
  at_scales.get i h

/-- The climbing loop at 209. -/
theorem climb_spec {Λ r0 d : ℝ} {F : ℕ} (hΛ : 6 ≤ Λ) (hF : 10 ≤ F) :
    ∀ (e : ℕ) (l : List ℝ) (r : ℝ) (R : ℕ → ℝ) (N : ℕ → ℕ), Good Λ r0 l r →
      SReg Λ F l r R N → R 1 = d → r ≤ d → d < Λ ^ e * r →
      Reaches prog (6 * e) ⟨209, R, N⟩ (fun s => s.pc = 216 ∧ ∃ l' r',
        Good Λ r0 l' r' ∧ SReg Λ F l' r' s.R s.N ∧ LastCov Λ l' r' d ∧
        l'.length ≤ l.length + e ∧ (∀ d', Cov Λ l d' → Cov Λ l' d') ∧
        (∀ y, 9 < y → y < F → s.R y = R y) ∧ (∀ y, y ≠ 38 → s.N y = N y)) := by
  have Λ0 : 0 < Λ := by linarith
  intro e
  induction e with
  | zero =>
    intro l r R N _ _ _ h1 h2
    rw [pow_zero, one_mul] at h2
    exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
  | succ e ih =>
    intro l r R N hg hs h1d hrd hd
    have I1 : prog[209]? = some (.rmul 7 5 7) := IS (i := 41) rfl
    have I2 : prog[210]? = some (.rstore 38 7) := IS (i := 42) rfl
    have I3 : prog[210+1]? = some (.nadd 38 38 8) := IS (i := 43) rfl
    have I4 : prog[210+1+1]? = some (.radd 8 8 9) := IS (i := 44) rfl
    have I5 : prog[213]? = some (.rblt 1 7 216) := IS (i := 45) rfl
    have I6 : prog[214]? = some (.nblt 7 8 209) := IS (i := 46) rfl
    have ge : 0 < Λ * r := mul_pos Λ0 hg.rpos
    have hg' : Good Λ r0 (l ++ [Λ * r]) (Λ * r) :=
      hg.snoc ge (Or.inl (mul_div_cancel_right₀ _ hg.rpos.ne'))
    refine Reaches.mono (k := 6 * e + 1 + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
    apply i_rmul I1
    have v7 : R 5 * R 7 = Λ * r := by rw [hs.r5, hs.r7]
    rw [v7]
    have hs1 := hs.setr (r' := Λ * r) hF
    refine push_spec (k := 6 * e + 1 + 1) (r := Λ * r) hF hs1 (Function.update_self _ _ _) I2 I3 I4 ?_
    intro R2 N2 hs2 fr2 frN2
    have r21 : R2 1 = d := by
      rw [fr2 1 (by omega) (by omega), Function.update_of_ne (by omega)]; exact h1d
    have fr : ∀ y, 9 < y → y < F → R2 y = R y := by
      intro y y9 yF
      rw [fr2 y (by omega) yF, Function.update_of_ne (by omega)]
    by_cases hc : d < Λ * r
    · apply i_rblt_t I5 (by rw [r21, hs2.r7]; exact hc)
      apply Reaches.done
      refine ⟨rfl, l ++ [Λ * r], Λ * r, hg', hs2, LastCov.new Λ0 hg hrd hc, ?_,
        fun d' h => h.snoc, fr, frN2⟩
      rw [List.length_append, List.length_singleton]; omega
    · apply i_rblt_f I5 (by rw [r21, hs2.r7]; exact hc)
      apply i_nblt_t I6 (by rw [hs2.n7, hs2.n8]; omega)
      have hd' : d < Λ ^ e * (Λ * r) := by
        rw [← mul_assoc, ← pow_succ]; exact hd
      refine (ih _ _ R2 N2 hg' hs2 r21 (not_lt.1 hc) hd').seq (k2 := 0) ?_ (by omega)
      rintro s ⟨spc, l', r', g', s', c', len', cov', fr', frN'⟩
      apply Reaches.done
      refine ⟨spc, l', r', g', s', c', ?_, fun d' h => cov' d' h.snoc, ?_, ?_⟩
      · rw [List.length_append, List.length_singleton] at len'; omega
      · intro y y9 yF
        rw [fr' y y9 yF, fr y y9 yF]
      · intro y y38
        rw [frN' y y38, frN2 y y38]

/-- Handling one distance `d` (from position 198 to 216). -/
theorem one_spec {Λ r0 r d dp : ℝ} {F : ℕ} (hΛ : 6 ≤ Λ) (hF : 10 ≤ F) (l : List ℝ)
    (R : ℕ → ℝ) (N : ℕ → ℕ) (hg : Good Λ r0 l r) (hs : SReg Λ F l r R N) (h1 : R 1 = d)
    (hp : dp < r → dp ≤ d) (hlast : LastCov Λ l r dp ∨ r ≤ d) :
    Reaches prog 70 ⟨198, R, N⟩ (fun s => s.pc = 216 ∧ ∃ l' r',
      Good Λ r0 l' r' ∧ SReg Λ F l' r' s.R s.N ∧ LastCov Λ l' r' d ∧
      l'.length ≤ l.length + 10 ∧ (∀ d', Cov Λ l d' → Cov Λ l' d') ∧
      (∀ y, 9 < y → y < F → s.R y = R y) ∧ (∀ y, y ≠ 38 → s.N y = N y)) := by
  have Λ0 : 0 < Λ := by linarith
  have Λ1 : 1 < Λ := by linarith
  have I0 : prog[198]? = some (.rblt 1 7 216) := IS (i := 30) rfl
  have I1 : prog[199]? = some (.rmul 3 7 6) := IS (i := 31) rfl
  have I2 : prog[200]? = some (.rblt 1 3 209) := IS (i := 32) rfl
  have J1 : prog[201]? = some (.rstore 38 1) := IS (i := 33) rfl
  have J2 : prog[201+1]? = some (.nadd 38 38 8) := IS (i := 34) rfl
  have J3 : prog[201+1+1]? = some (.radd 8 8 9) := IS (i := 35) rfl
  have J4 : prog[204]? = some (.rmul 7 5 1) := IS (i := 36) rfl
  have K1 : prog[205]? = some (.rstore 38 7) := IS (i := 37) rfl
  have K2 : prog[205+1]? = some (.nadd 38 38 8) := IS (i := 38) rfl
  have K3 : prog[205+1+1]? = some (.radd 8 8 9) := IS (i := 39) rfl
  have K4 : prog[208]? = some (.nblt 7 8 216) := IS (i := 40) rfl
  by_cases hdr : d < r
  · apply i_rblt_t I0 (by rw [h1, hs.r7]; exact hdr)
    apply Reaches.done
    have hL : LastCov Λ l r dp := hlast.resolve_right (not_le.2 hdr)
    have hpd := hp hL.2.1
    refine ⟨rfl, l, r, hg, hs, ⟨le_trans hL.1 hpd, hdr, hL.2.2.2 d hpd hdr,
      fun d' a b => hL.2.2.2 d' (le_trans hpd a) b⟩, by omega, fun _ h => h,
      fun _ _ _ => rfl, fun _ _ => rfl⟩
  have hrd : r ≤ d := not_lt.1 hdr
  apply i_rblt_f I0 (by rw [h1, hs.r7]; exact hdr)
  apply i_rmul I1
  have v3 : R 7 * R 6 = r * Λ ^ 10 := by rw [hs.r7, hs.r6]
  rw [v3]
  have hs3 := hs.setR (i := 3) (v := r * Λ ^ 10) hF (by omega)
  have r31 : Function.update R 3 (r * Λ ^ 10) 1 = d := by
    rw [Function.update_of_ne (by omega)]; exact h1
  have fr3 : ∀ y, 9 < y → Function.update R 3 (r * Λ ^ 10) y = R y :=
    fun y y9 => Function.update_of_ne (by omega) _ _
  by_cases hbig : d < r * Λ ^ 10
  · apply i_rblt_t I2 (by rw [r31, Function.update_self]; exact hbig)
    refine (climb_spec hΛ hF 10 l r _ N hg hs3 r31 hrd (by rwa [mul_comm])).seq (k2 := 0) ?_
      (by omega)
    rintro s ⟨spc, l', r', g', s', c', len', cov', fr', frN'⟩
    apply Reaches.done
    exact ⟨spc, l', r', g', s', c', len', cov', fun y y9 yF => (fr' y y9 yF).trans (fr3 y y9), frN'⟩
  · apply i_rblt_f I2 (by rw [r31, Function.update_self]; exact hbig)
    have dpos : 0 < d := lt_of_lt_of_le hg.rpos hrd
    have g1 : Good Λ r0 (l ++ [d]) d := by
      refine hg.snoc dpos (Or.inr ?_)
      rw [le_div_iff₀ hg.rpos, mul_comm]
      exact not_lt.1 hbig
    refine Reaches.mono (k := 8) ?_ (by omega)
    refine push_spec (k := 5) (r := r) hF hs3 r31 J1 J2 J3 ?_
    intro R4 N4 hs4 fr4 frN4
    have r41 : R4 1 = d := by rw [fr4 1 (by omega) (by omega)]; exact r31
    apply i_rmul J4
    have v7 : R4 5 * R4 1 = Λ * d := by rw [hs4.r5, r41]
    rw [v7]
    have hs5 := hs4.setr (r' := Λ * d) hF
    have dd : d < Λ * d := by nlinarith
    refine push_spec (k := 1) (r := Λ * d) hF hs5 (Function.update_self _ _ _) K1 K2 K3 ?_
    intro R6 N6 hs6 fr6 frN6
    apply i_nblt_t K4 (by rw [hs6.n7, hs6.n8]; omega)
    apply Reaches.done
    refine ⟨rfl, l ++ [d] ++ [Λ * d], Λ * d,
      g1.snoc (mul_pos Λ0 dpos) (Or.inl (mul_div_cancel_right₀ _ dpos.ne')), hs6,
      LastCov.new Λ0 g1 le_rfl dd, ?_, fun d' h => h.snoc.snoc, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]; omega
    · intro y y9 yF
      show R6 y = R y
      rw [fr6 y (by omega) yF, Function.update_of_ne (by omega), fr4 y (by omega) yF, fr3 y y9]
    · intro y y38
      show N6 y = N y
      rw [frN6 y y38, frN4 y y38]

/-- The loop over the sorted distances (position 194 up to the store of the length). -/
theorem scan_spec {Λ r0 : ℝ} {F D m : ℕ} (hΛ : 6 ≤ Λ) (hF : 10 ≤ F) (hD : 10 ≤ D)
    (hDF : D + m ≤ F) (ds : ℕ → ℝ) (hsorted : ∀ i j, i ≤ j → j < m → ds i ≤ ds j) :
    ∀ (e j : ℕ) (l : List ℝ) (r : ℝ) (R : ℕ → ℝ) (N : ℕ → ℕ), j + e = m →
      Good Λ r0 l r → SReg Λ F l r R N → N 10 = D → N 12 = F → N 24 = m → N 39 = j →
      (∀ i < m, R (D+i) = ds i) →
      (∀ i < j, Cov Λ l (ds i)) →
      (if j = 0 then ∀ i < m, r ≤ ds i else LastCov Λ l r (ds (j-1))) →
      l.length ≤ 1 + 10 * j →
      Reaches prog (80 * e + 3) ⟨194, R, N⟩ (fun s => s.pc = 219 ∧ ∃ l' r',
        Good Λ r0 l' r' ∧ (∀ i < m, Cov Λ l' (ds i)) ∧ l'.length ≤ 1 + 10 * m ∧
        seg s.R F (l'.length + 1) = (l'.length : ℝ) :: l' ∧
        s.N 38 = F + 1 + l'.length ∧ (∀ y, y ≠ 38 → y ≠ 39 → y ≠ 40 → s.N y = N y)) := by
  have I0 : prog[194]? = some (.nblt 39 24 196) := IS (i := 26) rfl
  have I1 : prog[195]? = some (.nblt 7 8 218) := IS (i := 27) rfl
  have I2 : prog[196]? = some (.nadd 40 10 39) := IS (i := 28) rfl
  have I3 : prog[197]? = some (.rload 1 40) := IS (i := 29) rfl
  have I4 : prog[216]? = some (.nadd 39 39 8) := IS (i := 48) rfl
  have I5 : prog[217]? = some (.nblt 7 8 194) := IS (i := 49) rfl
  have I6 : prog[218]? = some (.rstore 12 8) := IS (i := 50) rfl
  intro e
  induction e with
  | zero =>
    intro j l r R N hje hg hs n10 n12 n24 n39 hds hcov _ hlen
    have f : ¬ N 39 < N 24 := by omega
    refine Reaches.mono (k := 3) ?_ (by omega)
    apply i_nblt_f I0 f
    apply i_nblt_t I1 (by rw [hs.n7, hs.n8]; omega)
    apply i_rstore I6
    apply Reaches.done
    refine ⟨rfl, l, r, hg, fun i hi => hcov i (by omega), by omega, ?_, hs.n38, fun _ _ _ _ => rfl⟩
    show seg (Function.update R (N 12) (R 8)) F (l.length + 1) = (l.length : ℝ) :: l
    rw [n12, seg_succ, Function.update_self, hs.r8]
    congr 1
    conv_rhs => rw [← hs.store]
    apply seg_congr
    intro y y1 y2
    rw [Function.update_of_ne (by omega)]
  | succ e ih =>
    intro j l r R N hje hg hs n10 n12 n24 n39 hds hcov hlast hlen
    have jm : j < m := by omega
    have t : N 39 < N 24 := by omega
    refine Reaches.mono (k := 70 + (80 * e + 3 + 1 + 1) + 1 + 1 + 1) ?_ (by omega)
    apply i_nblt_t I0 t
    apply i_nadd I2
    apply i_rload I3
    set N1 := Function.update N 40 (N 10 + N 39) with hN1
    have v : R (N1 40) = ds j := by
      rw [hN1, Function.update_self, n10, n39]; exact hds j jm
    rw [v]
    have hs1 : SReg Λ F l r (Function.update R 1 (ds j)) N1 :=
      (hs.setR (i := 1) hF (by omega)).setN (by omega) (by omega) (by omega)
    have hp : (if j = 0 then (0:ℝ) else ds (j-1)) < r →
        (if j = 0 then (0:ℝ) else ds (j-1)) ≤ ds j → True := fun _ _ => trivial
    have key : ∃ dp : ℝ, (dp < r → dp ≤ ds j) ∧ (LastCov Λ l r dp ∨ r ≤ ds j) := by
      by_cases j0 : j = 0
      · rw [if_pos j0] at hlast
        exact ⟨r, fun h => absurd h (lt_irrefl _), Or.inr (hlast j jm)⟩
      · rw [if_neg j0] at hlast
        exact ⟨ds (j-1), fun _ => hsorted _ _ (by omega) jm, Or.inl hlast⟩
    obtain ⟨dp, k1, k2⟩ := key
    refine (one_spec hΛ hF l _ N1 hg hs1 (Function.update_self _ _ _) k1 k2).seq
      (k2 := 80 * e + 3 + 1 + 1) ?_ le_rfl
    rintro ⟨pc, R2, N2⟩ ⟨spc, l', r', g', s', c', len', cov', fr', frN'⟩
    simp only at spc s' fr' frN'
    subst spc
    have w : ∀ y, y ≠ 38 → y ≠ 40 → N2 y = N y := fun y y38 y40 => by
      rw [frN' y y38, hN1, Function.update_of_ne y40]
    apply i_nadd I4
    set N3 := Function.update N2 39 (N2 39 + N2 8) with hN3
    have hs3 : SReg Λ F l' r' R2 N3 := s'.setN (by omega) (by omega) (by omega)
    apply i_nblt_t I5 (by rw [hs3.n7, hs3.n8]; omega)
    have a39 : N3 39 = j + 1 := by
      rw [hN3, Function.update_self, w 39 (by omega) (by omega), w 8 (by omega) (by omega), n39,
        hs.n8]
    refine (ih (j+1) l' r' R2 N3 (by omega) g' hs3 ?_ ?_ ?_ a39 ?_ ?_ ?_ ?_).seq (k2 := 0) ?_ (by omega)
    · rw [hN3, Function.update_of_ne (by omega), w 10 (by omega) (by omega), n10]
    · rw [hN3, Function.update_of_ne (by omega), w 12 (by omega) (by omega), n12]
    · rw [hN3, Function.update_of_ne (by omega), w 24 (by omega) (by omega), n24]
    · intro i im
      rw [fr' (D+i) (by omega) (by omega), Function.update_of_ne (by omega)]
      exact hds i im
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · exact cov' _ (hcov i h)
      · rw [h]; exact c'.2.2.1
    · rw [if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel]; exact c'
    · omega
    rintro s ⟨spc, l'', r'', g'', c'', len'', seg'', n38'', frN''⟩
    apply Reaches.done
    refine ⟨spc, l'', r'', g'', c'', len'', seg'', n38'', ?_⟩
    intro y y38 y39 y40
    rw [frN'' y y38 y39 y40, hN3, Function.update_of_ne y39, w y y38 y40]

end MinDilationTree.Sublinear.Dev.Lem27
end

section
set_option autoImplicit false

namespace MinDilationTree.Sublinear.Dev.Lem27

open MatMulTimeLP MinDilationTree.Sublinear MinDilationTree.Sublinear.Supplement
open MinDilationTree.Sublinear.Dev.RAM MinDilationTree.Sublinear.Dev.Sort

/-! ## The input -/

theorem flat_pairs {α : Type} (f g : α → ℝ) :
    ∀ (L : List α), (L.flatMap fun i => [f i, g i]).length = 2 * L.length ∧
      ∀ k (h : k < L.length),
        (L.flatMap fun i => [f i, g i])[2*k]? = some (f L[k]) ∧
        (L.flatMap fun i => [f i, g i])[2*k+1]? = some (g L[k])
  | [] => ⟨rfl, fun k h => absurd h (by simp)⟩
  | x :: L => by
    obtain ⟨l, ih⟩ := flat_pairs f g L
    refine ⟨?_, fun k h => ?_⟩
    · rw [List.flatMap_cons, List.length_append, l]
      simp; omega
    · cases k with
      | zero => simp
      | succ k =>
        have h' : k < L.length := by simpa using h
        obtain ⟨a, b⟩ := ih k h'
        have e1 : 2 * (k+1) = 2 * k + 2 := by omega
        have e2 : 2 * (k+1) + 1 = (2 * k + 1) + 2 := by omega
        rw [List.flatMap_cons]
        constructor
        · rw [e1, List.getElem?_append_right (by simp)]
          simpa using a
        · rw [e2, List.getElem?_append_right (by simp)]
          simpa using b

noncomputable def input {n : ℕ} (p : Fin n → Plane) (Λ : ℝ) : List ℝ := enc p ++ [Λ]

noncomputable def Xc {n : ℕ} (p : Fin n → Plane) (a : ℕ) : ℝ :=
  if h : a < n then p ⟨a, h⟩ 0 else 0

noncomputable def Yc {n : ℕ} (p : Fin n → Plane) (a : ℕ) : ℝ :=
  if h : a < n then p ⟨a, h⟩ 1 else 0

theorem input_facts {n : ℕ} (p : Fin n → Plane) (Λ : ℝ) :
    (input p Λ).length = 2 * n + 2 ∧ (input p Λ).getD 0 0 = n ∧
    (∀ a < n, (input p Λ).getD (1 + 2 * a) 0 = Xc p a) ∧
    (∀ a < n, (input p Λ).getD (2 + 2 * a) 0 = Yc p a) ∧
    (input p Λ).getD (2 * n + 1) 0 = Λ ∧
    (∀ k, 2 * n + 2 ≤ k → (input p Λ).getD k 0 = 0) := by
  obtain ⟨l, h⟩ := flat_pairs (fun i : Fin n => p i 0) (fun i => p i 1) (List.finRange n)
  rw [List.length_finRange] at l
  have e : input p Λ = (n : ℝ) :: (((List.finRange n).flatMap fun i => [p i 0, p i 1]) ++ [Λ]) := rfl
  have len : (input p Λ).length = 2 * n + 2 := by
    rw [e, List.length_cons, List.length_append, l]; rfl
  refine ⟨len, by rw [e]; rfl, ?_, ?_, ?_, ?_⟩
  · intro a ha
    have h' := (h a (by simpa using ha)).1
    have e1 : 1 + 2 * a = 2 * a + 1 := by omega
    rw [e, e1, List.getD_cons_succ, List.getD_append _ _ _ _ (by omega),
      List.getD_eq_getElem?_getD, h']
    simp [Xc, ha]
  · intro a ha
    have h' := (h a (by simpa using ha)).2
    have e1 : 2 + 2 * a = (2 * a + 1) + 1 := by omega
    rw [e, e1, List.getD_cons_succ, List.getD_append _ _ _ _ (by omega),
      List.getD_eq_getElem?_getD, h']
    simp [Yc, ha]
  · rw [e, List.getD_cons_succ, List.getD_append_right _ _ _ _ (by omega), l, Nat.sub_self]
    rfl
  · intro k hk
    rw [List.getD_eq_default]
    omega

/-! ## Phase 1 for all inputs -/

theorem at_block (pre code post : List Instr) (b : ℕ) (hb : pre.length = b)
    (e : pre ++ code ++ post = prog) : At prog b code := by
  rw [← e, ← hb]; exact at_append pre code post

theorem at_cnts : At prog 7 (cnt 7 1 3 true 51) ∧ At prog 18 (cnt 18 1 3 false 51) ∧
    At prog 29 (cnt 29 2 4 true 51) ∧ At prog 40 (cnt 40 2 4 false 51) := by
  set p0 : List Instr := [ .rblt 1 3 7, .rblt 3 1 18, .rblt 2 4 29, .rblt 4 2 40,
    .rconst 4 1, .rconst 5 1, .halt ] with hp0
  set rest := bases ++ copyIn ++ dists ++ sortCode 112 168 ++ scales ++ output with hrest
  set c1 := cnt 7 1 3 true 51 with h1
  set c2 := cnt 18 1 3 false 51 with h2
  set c3 := cnt 29 2 4 true 51 with h3
  set c4 := cnt 40 2 4 false 51 with h4
  have e : prog = p0 ++ c1 ++ c2 ++ c3 ++ c4 ++ rest := by
    simp only [prog, head, hp0, h1, h2, h3, h4, hrest, List.append_assoc]
  have l0 : p0.length = 7 := by rw [hp0]; rfl
  have l1 : c1.length = 11 := by rw [h1]; rfl
  have l2 : c2.length = 11 := by rw [h2]; rfl
  have l3 : c3.length = 11 := by rw [h3]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact at_block p0 c1 (c2 ++ c3 ++ c4 ++ rest) 7 l0 (by rw [e]; simp only [List.append_assoc])
  · exact at_block (p0 ++ c1) c2 (c3 ++ c4 ++ rest) 18 (by simp only [List.length_append, l0, l1])
      (by rw [e]; simp only [List.append_assoc])
  · exact at_block (p0 ++ c1 ++ c2) c3 (c4 ++ rest) 29
      (by simp only [List.length_append, l0, l1, l2]) (by rw [e]; simp only [List.append_assoc])
  · exact at_block (p0 ++ c1 ++ c2 ++ c3) c4 rest 40
      (by simp only [List.length_append, l0, l1, l2, l3]) (by rw [e])

/-- After phase 1: position 51, `n` counted, only `R 0` changed. -/
def Counted (n : ℕ) (R : ℕ → ℝ) (s : State) : Prop :=
  s.pc = 51 ∧ (∀ x, x ≠ 0 → s.R x = R x) ∧ s.N 1 = n ∧ s.N 7 = 0 ∧ s.N 8 = 1 ∧
    (∀ x, x ≠ 1 → x ≠ 8 → s.N x = 0)

theorem phase1 (n : ℕ) (R : ℕ → ℝ) (hn : R 0 = n)
    (h : R 1 ≠ R 3 ∨ R 2 ≠ R 4) :
    Reaches prog (4 * n + 14) ⟨0, R, fun _ => 0⟩ (Counted n R) := by
  have I0 : prog[0]? = some (.rblt 1 3 7) := getH rfl
  have I1 : prog[1]? = some (.rblt 3 1 18) := getH rfl
  have I2 : prog[2]? = some (.rblt 2 4 29) := getH rfl
  have I3 : prog[3]? = some (.rblt 4 2 40) := getH rfl
  obtain ⟨a1, a2, a3, a4⟩ := at_cnts
  by_cases c1 : R 1 < R 3
  · refine Reaches.mono (k := 4 * n + 10 + 1) ?_ (by omega)
    apply i_rblt_t I0 c1
    exact cnt_spec a1 (by omega) (by omega) (by omega) n R hn (by simpa using c1)
  by_cases c2 : R 3 < R 1
  · refine Reaches.mono (k := 4 * n + 10 + 1 + 1) ?_ (by omega)
    apply i_rblt_f I0 c1
    apply i_rblt_t I1 c2
    exact cnt_spec a2 (by omega) (by omega) (by omega) n R hn (by simpa using c2)
  have e13 : R 1 = R 3 := le_antisymm (not_lt.1 c2) (not_lt.1 c1)
  by_cases c3 : R 2 < R 4
  · refine Reaches.mono (k := 4 * n + 10 + 1 + 1 + 1) ?_ (by omega)
    apply i_rblt_f I0 c1
    apply i_rblt_f I1 c2
    apply i_rblt_t I2 c3
    exact cnt_spec a3 (by omega) (by omega) (by omega) n R hn (by simpa using c3)
  by_cases c4 : R 4 < R 2
  · refine Reaches.mono (k := 4 * n + 10 + 1 + 1 + 1 + 1) ?_ (by omega)
    apply i_rblt_f I0 c1
    apply i_rblt_f I1 c2
    apply i_rblt_f I2 c3
    apply i_rblt_t I3 c4
    exact cnt_spec a4 (by omega) (by omega) (by omega) n R hn (by simpa using c4)
  have e24 : R 2 = R 4 := le_antisymm (not_lt.1 c4) (not_lt.1 c3)
  rcases h with h | h
  · exact absurd e13 h
  · exact absurd e24 h

/-! ## Output copy -/

theorem output_spec (n F len : ℕ) (R : ℕ → ℝ) (N : ℕ → ℕ) (n1 : N 1 = n) (n7 : N 7 = 0)
    (n8 : N 8 = 1) (n12 : N 12 = F) (n38 : N 38 = F + 1 + len) (hF : 2 * n + 3 + len ≤ F) :
    Reaches prog (6 * (len + 1) + 8) ⟨219, R, N⟩ (fun s => s.pc = 230 ∧
      ∀ t < len + 1, s.R (2 * n + 2 + t) = R (F + t)) := by
  have I : ∀ i {x : Instr}, output[i]? = some x → prog[219+i]? = some x :=
    fun i _ h => at_output.get i h
  set O := 2 * n + 2 with hO
  have loop : ∀ (d t : ℕ) (R' : ℕ → ℝ) (N' : ℕ → ℕ), t + d = len + 1 → N' 7 = 0 → N' 8 = 1 →
      N' 38 = F + 1 + len → N' 41 = O + t → N' 42 = F + t →
      (∀ x, F ≤ x → R' x = R x) → (∀ i < t, R' (O + i) = R (F + i)) →
      Reaches prog (6 * d + 2) ⟨223, R', N'⟩ (fun s => s.pc = 230 ∧
        ∀ i < len + 1, s.R (O + i) = R (F + i)) := by
    intro d
    induction d with
    | zero =>
      intro t R' N' h m7 m8 m38 m41 m42 hfr hcp
      have f : ¬ N' 42 < N' 38 := by omega
      apply i_nblt_f (I 4 rfl) f
      apply i_nblt_t (I 5 rfl) (by omega)
      apply Reaches.done
      exact ⟨rfl, fun i hi => hcp i (by omega)⟩
    | succ d ih =>
      intro t R' N' h m7 m8 m38 m41 m42 hfr hcp
      have tt : N' 42 < N' 38 := by omega
      refine Reaches.mono (k := 6 * d + 2 + 1 + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
      apply i_nblt_t (I 4 rfl) tt
      apply i_rload (I 6 rfl)
      apply i_rstore (I 7 rfl)
      apply i_nadd (I 8 rfl)
      apply i_nadd (I 9 rfl)
      apply i_nblt_t (I 10 rfl) (by simp [Function.update_apply, m7, m8])
      have v : R' (N' 42) = R (F + t) := by rw [m42]; exact hfr _ (by omega)
      have eR : Function.update (Function.update R' 0 (R' (N' 42))) (N' 41)
          (Function.update R' 0 (R' (N' 42)) 0) =
          Function.update (Function.update R' 0 (R (F+t))) (O+t) (R (F+t)) := by
        rw [Function.update_self, v, m41]
      rw [eR]
      refine ih (t+1) _ _ (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · simp [Function.update_apply, m7]
      · simp [Function.update_apply, m8]
      · simp [Function.update_apply, m38]
      · simp [Function.update_apply, m41, m8]; omega
      · simp [Function.update_apply, m42, m8]; omega
      · intro x hx
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hfr x hx
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | h'
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hcp i h'
        · rw [h', Function.update_self]
  refine Reaches.mono (k := 6 * (len + 1) + 2 + 1 + 1 + 1 + 1) ?_ (by omega)
  apply i_nadd (I 0 rfl)
  apply i_nadd (I 1 rfl)
  apply i_nadd (I 2 rfl)
  apply i_nadd (I 3 rfl)
  refine loop (len+1) 0 R _ (by omega) ?_ ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    (fun i hi => absurd hi (by omega))
  · simp [Function.update_apply, n7]
  · simp [Function.update_apply, n8]
  · simp [Function.update_apply, n38]
  · simp [Function.update_apply, n1, n8]; omega
  · simp [Function.update_apply, n7, n12]

/-! ## The whole run (general case) -/

noncomputable def T (n m e : ℕ) : ℕ :=
  (4 * n + 14) + (4 * n + 14) + (6 * (2 * n + 22) + 8) + (n * (20 * n + 10) + 8)
    + (e * (64 * m + 20) + 3) + 40 + (80 * m + 3) + (6 * (1 + 10 * m + 1) + 8)

theorem dst_eq {n : ℕ} (p : Fin n → Plane) (a b : Fin n) :
    ‖p a - p b‖ = dst (Xc p) (Yc p) a b := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  unfold dst Xc Yc
  rw [dif_pos a.2, dif_pos b.2, dif_pos a.2, dif_pos b.2]
  congr 1
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Fin.eta]
  ring

set_option maxHeartbeats 1600000 in
theorem run_general {n : ℕ} (p : Fin n → Plane) (hp : Function.Injective p) (Λ : ℝ) (hΛ : 6 ≤ Λ)
    (h : (input p Λ).getD 1 0 ≠ (input p Λ).getD 3 0 ∨
      (input p Λ).getD 2 0 ≠ (input p Λ).getD 4 0) :
    ∃ m e : ℕ, m ≤ n * n ∧ e = Nat.clog 2 m ∧
      Reaches prog (T n m e) (initState (input p Λ)) (fun s => s.pc = 230 ∧
        ∃ l : List ℝ, (∀ t (ht : t < l.length + 1),
            s.R ((input p Λ).length + t) = ((l.length : ℝ) :: l)[t]'(by simpa using ht)) ∧
          IsCompressedScaleSequence p Λ l ∧ l.length ≤ 11 * (n ^ 2 + 1)) := by
  obtain ⟨flen, f0, fX, fY, fΛ, _⟩ := input_facts p Λ
  set R0 : ℕ → ℝ := fun i => (input p Λ).getD i 0 with hR0
  set X := Xc p with hX
  set Y := Yc p with hY
  set m := (tri X Y n 0).length with hm
  have hmn : m ≤ n * n := by
    have := tri_length_le X Y n 0
    simpa [hm] using this
  set e := Nat.clog 2 m with he
  refine ⟨m, e, hmn, rfl, ?_⟩
  have start : initState (input p Λ) = ⟨0, R0, fun _ => 0⟩ := rfl
  rw [start]
  -- phase 1
  refine (phase1 n R0 f0 h).seq
    (k2 := T n m e - (4 * n + 14)) ?_ (by unfold T; omega)
  rintro ⟨pc1, R1, N1⟩ ⟨spc, sR, s1, s7, s8, s0⟩
  simp only at spc sR s1 s7 s8 s0
  subst spc
  -- phase 2
  refine (bases_spec n R1 N1 s1 s7 s8 (s0 2 (by omega) (by omega))
    (s0 3 (by omega) (by omega))).seq
    (k2 := T n m e - (4 * n + 14) - (4 * n + 14)) ?_ (by unfold T; omega)
  rintro ⟨pc2, R2, N2⟩ ⟨spc, sR2, t1, t7, t8, S, hS, t4, t9, t10, t11, t12⟩
  simp only at spc sR2 t1 t7 t8 t4 t9 t10 t11 t12
  subst spc
  -- phase 3
  refine (copyIn_spec n (16 * S) R2 N2 t1 t7 t8 t9 (by omega)).seq
    (k2 := T n m e - (4 * n + 14) - (4 * n + 14) - (6 * (2 * n + 22) + 8)) ?_
    (by unfold T; omega)
  rintro ⟨pc3, R3, N3⟩ ⟨spc, hcp, same3⟩
  simp only at spc hcp same3
  subst spc
  have v3 : ∀ x, x ∉ [13, 14, 15] → N3 x = N2 x := same3
  have copied : ∀ t, 1 ≤ t → t < 2 * n + 22 → R3 (16 * S + t) = R0 t := by
    intro t a b
    rw [hcp t a b, sR2, sR t (by omega)]
  -- phase 4
  refine (dists_spec n (16 * S) (18 * S) X Y (by omega) (by omega) R3 N3
    (by rw [v3 1 (by simp), t1]) (by rw [v3 7 (by simp), t7]) (by rw [v3 8 (by simp), t8])
    (by rw [v3 9 (by simp), t9]) (by rw [v3 10 (by simp), t10])
    (fun a ha => by
      rw [add_assoc, copied (1 + 2 * a) (by omega) (by omega)]; exact fX a ha)
    (fun a ha => by
      rw [add_assoc, copied (2 + 2 * a) (by omega) (by omega)]; exact fY a ha)).seq
    (k2 := T n m e - (4 * n + 14) - (4 * n + 14) - (6 * (2 * n + 22) + 8)
      - (n * (20 * n + 10) + 8)) ?_ (by unfold T; omega)
  rintro ⟨pc4, R4, N4⟩ ⟨spc, u24, useg, ufr, same4⟩
  simp only at spc u24 useg ufr same4
  subst spc
  have v4 : ∀ x, x ∉ [13, 14, 15] → x ∉ [16, 17, 18, 19, 20, 21, 22, 23, 24] → N4 x = N2 x :=
    fun x a b => (same4 x b).trans (v3 x a)
  -- phase 5
  refine (sort_spec at_sort (18 * S) (19 * S) m e (by omega) (by omega)
    (Nat.le_pow_clog (by omega) m) R4 N4
    (by rw [v4 7 (by simp) (by simp), t7]) (by rw [v4 8 (by simp) (by simp), t8])
    (by rw [v4 10 (by simp) (by simp), t10]) (by rw [v4 11 (by simp) (by simp), t11])
    (by rw [u24])).seq
    (k2 := 40 + (80 * m + 3) + (6 * (1 + 10 * m + 1) + 8)) ?_ (by unfold T; omega)
  rintro ⟨pc5, R5, N5⟩ ⟨spc, sperm, ssorted, sfr, same5⟩
  simp only at spc sperm ssorted sfr same5
  subst spc
  have v5 : ∀ x, x ∉ [13, 14, 15] → x ∉ [16, 17, 18, 19, 20, 21, 22, 23, 24] →
      x ∉ [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] → N5 x = N2 x :=
    fun x a b c => (same5 x c).trans (v4 x a b)
  have w7 : N5 7 = 0 := by rw [v5 7 (by simp) (by simp) (by simp), t7]
  have w8 : N5 8 = 1 := by rw [v5 8 (by simp) (by simp) (by simp), t8]
  have w9 : N5 9 = 16 * S := by rw [v5 9 (by simp) (by simp) (by simp), t9]
  have w10 : N5 10 = 18 * S := by rw [v5 10 (by simp) (by simp) (by simp), t10]
  have w12 : N5 12 = 20 * S := by rw [v5 12 (by simp) (by simp) (by simp), t12]
  have w1 : N5 1 = n := by rw [v5 1 (by simp) (by simp) (by simp), t1]
  have w24 : N5 24 = m := by rw [same5 24 (by simp), u24]
  set ds : ℕ → ℝ := fun i => R5 (18 * S + i) with hds
  have seg5 : seg R5 (18 * S) m = (List.range m).map ds := rfl
  have mem5 : ∀ d, d ∈ tri X Y n 0 ↔ ∃ i < m, ds i = d := by
    intro d
    rw [useg] at sperm
    rw [← sperm.mem_iff, seg5, List.mem_map]
    simp only [List.mem_range]
  have sorted : ∀ i j, i ≤ j → j < m → ds i ≤ ds j := by
    intro i j hij hj
    rcases eq_or_lt_of_le hij with h | h
    · rw [h]
    rw [seg5, List.pairwise_map, List.pairwise_iff_getElem] at ssorted
    have := ssorted i j (by simp; omega) (by simpa using hj) h
    simpa using this
  have dpos : ∀ i < m, 0 < ds i := by
    intro i hi
    obtain ⟨a, b, hab, hb, hd⟩ := (mem_tri X Y n (ds i)).1 ((mem5 _).2 ⟨i, hi, rfl⟩)
    have han : a < n := by omega
    have := dst_eq p ⟨a, han⟩ ⟨b, hb⟩
    rw [hd]
    show 0 < dst X Y a b
    rw [← show ‖p ⟨a, han⟩ - p ⟨b, hb⟩‖ = dst X Y a b from this, norm_pos_iff, sub_ne_zero]
    intro hc
    have := Fin.mk.inj_iff.1 (hp hc)
    omega
  have RΛ : R5 (16 * S + (2 * n + 1)) = Λ := by
    rw [sfr _ (by omega) (Or.inl (by omega)), ufr _ (by omega) (by omega),
      copied (2 * n + 1) (by omega) (by omega)]
    exact fΛ
  have Λ0 : 0 < Λ := by linarith
  -- phase 6: the prefix of the scale generation
  set r0 : ℝ := if m = 0 then 1 else ds 0 / 2 with hr0
  have r0pos : 0 < r0 := by
    rw [hr0]; split_ifs with c
    · exact one_pos
    · exact half_pos (dpos 0 (Nat.pos_of_ne_zero c))
  have g0 : Good Λ r0 [r0] r0 :=
    ⟨⟨[], rfl⟩, rfl, r0pos, fun i i1 hi => by simp at hi; omega⟩
  have pre : Reaches prog 40 ⟨168, R5, N5⟩ (fun s => s.pc = 194 ∧
      SReg Λ (20 * S) [r0] r0 s.R s.N ∧ s.N 10 = 18 * S ∧ s.N 12 = 20 * S ∧ s.N 24 = m ∧
      s.N 39 = 0 ∧ s.N 1 = n ∧ ∀ i < m, s.R (18 * S + i) = ds i) := by
    have J : ∀ i {x : Instr}, scales[i]? = some x → prog[168+i]? = some x := fun i _ h => IS h
    apply i_nadd (J 0 rfl)
    apply i_nadd (J 1 rfl)
    apply i_nadd (J 2 rfl)
    apply i_rload (J 3 rfl)
    apply i_rmul (J 4 rfl)
    apply i_rmul (J 5 rfl)
    apply i_rmul (J 6 rfl)
    apply i_rmul (J 7 rfl)
    apply i_rmul (J 8 rfl)
    apply i_rmul (J 9 rfl)
    apply i_rmul (J 10 rfl)
    apply i_rmul (J 11 rfl)
    apply i_rmul (J 12 rfl)
    apply i_rconst (J 13 rfl)
    apply i_rconst (J 14 rfl)
    apply i_nadd (J 15 rfl)
    generalize hNa : Function.update (β := fun _ : ℕ => ℕ) _ 38 _ = Na
    generalize hRa : Function.update (β := fun _ : ℕ => ℝ) _ 8 (0:ℝ) = Ra
    have Na38 : Na 38 = 20 * S + 1 := by
      rw [← hNa]; simp [Function.update_apply, w8, w12]
    have Na_other : ∀ x, x ≠ 37 → x ≠ 38 → Na x = N5 x := by
      intro x a b
      rw [← hNa]; simp [Function.update_apply, a, b]
    have a37 : N5 9 + N5 1 + N5 1 + N5 8 = 16 * S + (2 * n + 1) := by omega
    have Ra_spec : Ra 5 = Λ ∧ Ra 6 = Λ ^ 10 ∧ Ra 8 = 0 ∧ Ra 9 = 1 ∧
        ∀ x, 10 ≤ x → Ra x = R5 x := by
      rw [← hRa]
      have q : R5 (N5 9 + N5 1 + N5 1 + N5 8) = Λ := by rw [a37]; exact RΛ
      refine ⟨?_, ?_, ?_, ?_, fun x hx => ?_⟩
      · simp [Function.update_apply, q]
      · simp [Function.update_apply, q]; ring
      · simp
      · simp [Function.update_apply]
      · have h5 : x ≠ 5 := by omega
        have h6 : x ≠ 6 := by omega
        have h8 : x ≠ 8 := by omega
        have h9 : x ≠ 9 := by omega
        simp [Function.update_apply, h5, h6, h8, h9]
    obtain ⟨q5, q6, q8, q9, qfr⟩ := Ra_spec
    have Na7 : Na 7 = 0 := by rw [Na_other 7 (by omega) (by omega), w7]
    have Na8 : Na 8 = 1 := by rw [Na_other 8 (by omega) (by omega), w8]
    have Na10 : Na 10 = 18 * S := by rw [Na_other 10 (by omega) (by omega), w10]
    have Na24 : Na 24 = m := by rw [Na_other 24 (by omega) (by omega), w24]
    -- compute `r₀` and store it
    have rest : ∀ (k : ℕ) (Rb : ℕ → ℝ), Rb 7 = r0 → (∀ x, x ≠ 1 → x ≠ 2 → x ≠ 7 → Rb x = Ra x) →
        4 ≤ k → Reaches prog k ⟨190, Rb, Na⟩ (fun s => s.pc = 194 ∧
          SReg Λ (20 * S) [r0] r0 s.R s.N ∧ s.N 10 = 18 * S ∧ s.N 12 = 20 * S ∧ s.N 24 = m ∧
          s.N 39 = 0 ∧ s.N 1 = n ∧ ∀ i < m, s.R (18 * S + i) = ds i) := by
      intro k Rb b7 bfr hk
      refine Reaches.mono (k := 1 + 1 + 1 + 1) ?_ (by omega)
      have hs : SReg Λ (20 * S) [] r0 Rb Na := by
        constructor
        · rw [bfr 5 (by omega) (by omega) (by omega), q5]
        · rw [bfr 6 (by omega) (by omega) (by omega), q6]
        · exact b7
        · rw [bfr 8 (by omega) (by omega) (by omega), q8]; simp
        · rw [bfr 9 (by omega) (by omega) (by omega), q9]
        · rfl
        · exact Na7
        · exact Na8
        · simpa using Na38
      have K1 : prog[190]? = some (.rstore 38 7) := IS (i := 22) rfl
      have K2 : prog[190+1]? = some (.nadd 38 38 8) := IS (i := 23) rfl
      have K3 : prog[190+1+1]? = some (.radd 8 8 9) := IS (i := 24) rfl
      have K4 : prog[193]? = some (.nconst 39 0) := IS (i := 25) rfl
      refine push_spec (k := 1) (x := r0) (by omega) hs b7 K1 K2 K3 ?_
      intro R' N' hs' fr' frN'
      apply i_nconst K4
      apply Reaches.done
      refine ⟨rfl, hs'.setN (by omega) (by omega) (by omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only
        rw [Function.update_of_ne (by omega), frN' 10 (by omega), Na10]
      · simp only
        rw [Function.update_of_ne (by omega), frN' 12 (by omega),
          Na_other 12 (by omega) (by omega), w12]
      · simp only
        rw [Function.update_of_ne (by omega), frN' 24 (by omega), Na24]
      · simp
      · simp only
        rw [Function.update_of_ne (by omega), frN' 1 (by omega),
          Na_other 1 (by omega) (by omega), w1]
      · intro i hi
        simp only
        rw [fr' _ (by omega) (by omega), bfr _ (by omega) (by omega) (by omega),
          qfr _ (by omega)]
    have I16 : prog[184]? = some (.nblt 7 24 187) := IS (i := 16) rfl
    have I17 : prog[185]? = some (.rconst 7 1) := IS (i := 17) rfl
    have I18 : prog[186]? = some (.nblt 7 8 190) := IS (i := 18) rfl
    have I19 : prog[187]? = some (.rload 1 10) := IS (i := 19) rfl
    have I20 : prog[188]? = some (.rconst 2 2) := IS (i := 20) rfl
    have I21 : prog[189]? = some (.rdiv 7 1 2) := IS (i := 21) rfl
    by_cases m0 : m = 0
    · apply i_nblt_f I16 (by omega)
      apply i_rconst I17
      apply i_nblt_t I18 (by omega)
      refine rest _ _ ?_ ?_ (by omega)
      · rw [Function.update_self, hr0, if_pos m0]
      · intro x _ _ h7
        rw [Function.update_of_ne h7]
    · apply i_nblt_t I16 (by omega)
      apply i_rload I19
      apply i_rconst I20
      apply i_rdiv I21
      refine rest _ _ ?_ ?_ (by omega)
      · have : Ra (Na 10) = ds 0 := by
          rw [Na10, qfr _ (by omega)]; rfl
        rw [Function.update_self, hr0, if_neg m0, Function.update_of_ne (by omega),
          Function.update_self, Function.update_self, this]
      · intro x h1 h2 h7
        rw [Function.update_of_ne h7, Function.update_of_ne h2, Function.update_of_ne h1]
  refine pre.seq (k2 := (80 * m + 3) + (6 * (1 + 10 * m + 1) + 8)) ?_ (by omega)
  rintro ⟨pc6, R6, N6⟩ ⟨spc, hs6, x10, x12, x24, x39, x1, xds⟩
  simp only at spc hs6 x10 x12 x24 x39 x1 xds
  subst spc
  have start6 : if (0:ℕ) = 0 then ∀ i < m, r0 ≤ ds i
      else LastCov Λ [r0] r0 (ds (0-1)) := by
    rw [if_pos rfl]
    intro i hi
    have m0 : m ≠ 0 := by omega
    rw [hr0, if_neg m0]
    have h1 := sorted 0 i (by omega) hi
    have h2 := dpos 0 (by omega)
    linarith
  refine (scan_spec (r0 := r0) hΛ (F := 20 * S) (D := 18 * S) (m := m) (by omega) (by omega)
    (by omega) ds sorted m 0 [r0] r0 R6 N6 (by omega) g0 hs6 x10 x12 x24 x39 xds
    (fun i hi => absurd hi (by omega)) start6 (by simp)).seq
    (k2 := 6 * (1 + 10 * m + 1) + 8) ?_ (by omega)
  rintro ⟨pc7, R7, N7⟩ ⟨spc, l, r, gl, cov, len, lseg, y38, yfr⟩
  simp only at spc lseg y38 yfr
  subst spc
  -- phase 7
  have y7 : N7 7 = 0 := by rw [yfr 7 (by omega) (by omega) (by omega)]; exact hs6.n7
  have y8 : N7 8 = 1 := by rw [yfr 8 (by omega) (by omega) (by omega)]; exact hs6.n8
  refine (output_spec n (20 * S) l.length R7 N7
    (by rw [yfr 1 (by omega) (by omega) (by omega), x1]) y7 y8
    (by rw [yfr 12 (by omega) (by omega) (by omega), x12]) y38 (by omega)).seq
    (k2 := 0) ?_ (by omega)
  rintro ⟨pc8, R8, N8⟩ ⟨spc, hout⟩
  simp only at spc hout
  subst spc
  apply Reaches.done
  refine ⟨rfl, l, ?_, ?_, ?_⟩
  · intro t ht
    simp only
    rw [flen, hout t ht]
    have e1 : (seg R7 (20 * S) (l.length + 1))[t]'(by rw [seg_length]; exact ht) =
        R7 (20 * S + t) := by
      simp [seg]
    rw [← e1]
    exact List.getElem_of_eq lseg _
  · have cover : ∀ a b : Fin n, a ≠ b → ∃ i < m, ‖p a - p b‖ = ds i := by
      intro a b hab
      have key : ∀ a b : Fin n, a.val < b.val → ∃ i < m, ‖p a - p b‖ = ds i := by
        intro a b h
        have : dst X Y a b ∈ tri X Y n 0 := (mem_tri _ _ _ _).2 ⟨a, b, h, b.2, rfl⟩
        obtain ⟨i, hi, he⟩ := (mem5 _).1 this
        exact ⟨i, hi, by rw [dst_eq, he]⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
      · exact key a b h
      · rw [norm_sub_rev]; exact key b a h
    refine ⟨?_, gl.ratio, ?_, ?_⟩
    · intro hc
      have := gl.len
      rw [hc] at this
      simp at this
    · intro a b hab
      obtain ⟨i, hi, he⟩ := cover a b hab
      rw [he]
      exact cov i hi
    · intro a b hab
      obtain ⟨i, hi, he⟩ := cover a b hab
      have m0 : m ≠ 0 := by omega
      rw [gl.head, hr0, if_neg m0, he]
      have h1 := sorted 0 i (by omega) hi
      have h2 := dpos 0 (by omega)
      linarith
  · have : n ^ 2 = n * n := sq n
    omega

end MinDilationTree.Sublinear.Dev.Lem27

namespace MinDilationTree.Sublinear.Supplement

open MinDilationTree.Sublinear MatMulTimeLP
open MinDilationTree.Sublinear.Dev.RAM MinDilationTree.Sublinear.Dev.Lem27

theorem chk_lemma_27 :
    ∃ A : MatMulTimeLP.Program, FewInnerTSP.Admissible A ∧ ∃ K₀ : ℕ,
      (∀ (n : ℕ) (p : Fin n → Plane), Function.Injective p →
        ∀ Λ : ℝ, 6 ≤ Λ → ∀ ω : MatMulTimeLP.Tape,
          ∃ t : ℕ, MatMulTimeLP.HaltsAt A (enc p ++ [Λ]) ω t ∧
            ∃ R : List ℝ, OutputIs A (enc p ++ [Λ]) ω t (encodeReals R) ∧
              IsCompressedScaleSequence p Λ R ∧ R.length ≤ K₀ * (n ^ 2 + 1)) ∧
      ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
        ∀ (n : ℕ), n₀ ≤ n → ∀ (p : Fin n → Plane), Function.Injective p →
        ∀ Λ : ℝ, 6 ≤ Λ → ∀ ω : MatMulTimeLP.Tape, ∀ t : ℕ,
          MatMulTimeLP.HaltsAt A (enc p ++ [Λ]) ω t →
            (t : ℝ) + 1 ≤ C * (n : ℝ) ^ 2 * log₂ n := by
  -- the run of the program is the deterministic iteration
  have det : ∀ (inp : List ℝ) (ω : Tape) (t : ℕ),
      stateAt prog inp ω t = (nxt prog)^[t] (initState inp) := by
    intro inp ω t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', ← ih]
      show step prog ω t (stateAt prog inp ω t) = nxt prog (stateAt prog inp ω t)
      generalize stateAt prog inp ω t = s
      unfold nxt step
      cases h : prog[s.pc]? with
      | none => rfl
      | some i =>
        have hi := prog_admissible i (List.mem_of_getElem? h)
        cases i <;> first | rfl | exact absurd hi (by simp [FewInnerTSP.InstrAdmissible])
  have fixed : ∀ s : State, IsHalted prog s → nxt prog s = s := by
    intro s h
    unfold nxt step
    rcases h with h | h <;> rw [h]
  -- from a bounded reachability of a halted state
  have halts : ∀ (inp : List ℝ) (ω : Tape) (k : ℕ) (Q : State → Prop),
      (∀ s, Q s → IsHalted prog s) → Reaches prog k (initState inp) Q →
      ∃ t ≤ k, HaltsAt prog inp ω t ∧ Q (stateAt prog inp ω t) := by
    intro inp ω k Q hQ ⟨j, hj, hq⟩
    classical
    have ex : ∃ t, IsHalted prog (stateAt prog inp ω t) :=
      ⟨j, by rw [det]; exact hQ _ hq⟩
    have le : Nat.find ex ≤ j := Nat.find_min' ex (by rw [det]; exact hQ _ hq)
    refine ⟨Nat.find ex, le_trans le hj, ⟨Nat.find_spec ex, fun s hs => Nat.find_min ex hs⟩, ?_⟩
    have stay : ∀ d, (nxt prog)^[Nat.find ex + d] (initState inp)
        = stateAt prog inp ω (Nat.find ex) := by
      intro d
      induction d with
      | zero => rw [add_zero, det]
      | succ d ih =>
        rw [← add_assoc, Function.iterate_succ_apply', ih]
        exact fixed _ (Nat.find_spec ex)
    have := stay (j - Nat.find ex)
    rw [Nat.add_sub_cancel' le] at this
    rwa [this] at hq
  have halted230 : ∀ s : State, s.pc = 230 → IsHalted prog s := by
    intro s h
    right
    rw [h]
    exact at_output.get 11 rfl
  -- the main statement, with a time bound
  have main : ∀ (n : ℕ) (p : Fin n → Plane), Function.Injective p → ∀ Λ : ℝ, 6 ≤ Λ →
      ∀ ω : Tape, ∃ t : ℕ, HaltsAt prog (enc p ++ [Λ]) ω t ∧
        (2 ≤ n → ∃ m e : ℕ, m ≤ n * n ∧ e = Nat.clog 2 m ∧ t ≤ T n m e) ∧
        ∃ R : List ℝ, OutputIs prog (enc p ++ [Λ]) ω t (encodeReals R) ∧
          IsCompressedScaleSequence p Λ R ∧ R.length ≤ 11 * (n ^ 2 + 1) := by
    intro n p hp Λ hΛ ω
    have inp : enc p ++ [Λ] = input p Λ := rfl
    rw [inp]
    obtain ⟨flen, f0, fX, fY, fΛ, fz⟩ := input_facts p Λ
    -- reading the output
    have read : ∀ (t : ℕ) (R : List ℝ),
        (∀ j (hj : j < R.length + 1),
          (stateAt prog (input p Λ) ω t).R ((input p Λ).length + j)
            = ((R.length : ℝ) :: R)[j]'(by simpa using hj)) →
        OutputIs prog (input p Λ) ω t (encodeReals R) := by
      intro t R h j
      have hj : j.val < R.length + 1 := by
        have := j.2
        simp only [encodeReals, List.length_append, List.length_singleton] at this
        omega
      unfold outputAt
      rw [h j.val hj]
      rfl
    by_cases hc : (input p Λ).getD 1 0 ≠ (input p Λ).getD 3 0 ∨
        (input p Λ).getD 2 0 ≠ (input p Λ).getD 4 0
    · obtain ⟨m, e, hm, he, hr⟩ := run_general p hp Λ hΛ hc
      obtain ⟨t, ht, hh, hpc, R, hR, hseq, hlen⟩ := halts _ ω _ _ (fun s h => halted230 s h.1) hr
      exact ⟨t, hh, fun _ => ⟨m, e, hm, he, ht⟩, R, read t R hR, hseq, hlen⟩
    · push Not at hc
      obtain ⟨c13, c24⟩ := hc
      have n1 : n = 1 := by
        rcases Nat.lt_trichotomy n 1 with h | h | h
        · have n0 : n = 0 := by omega
          have a : (input p Λ).getD 1 0 = Λ := by
            subst n0; exact fΛ
          have b : (input p Λ).getD 3 0 = 0 := fz 3 (by omega)
          rw [a, b] at c13
          linarith
        · exact h
        · have a0 : 0 < n := by omega
          have a1 : 1 < n := h
          have x0 := fX 0 a0
          have x1 := fX 1 a1
          have y0 := fY 0 a0
          have y1 := fY 1 a1
          simp only [mul_zero, add_zero, mul_one] at x0 x1 y0 y1
          have ex : Xc p 0 = Xc p 1 := by rw [← x0, ← x1]; exact c13
          have ey : Yc p 0 = Yc p 1 := by rw [← y0, ← y1]; exact c24
          have : p ⟨0, a0⟩ = p ⟨1, a1⟩ := by
            unfold Xc at ex
            unfold Yc at ey
            rw [dif_pos a0, dif_pos a1] at ex ey
            ext i
            fin_cases i
            · exact ex
            · exact ey
          exact absurd (Fin.mk.inj_iff.1 (hp this)) (by omega)
      have I0 : prog[0]? = some (.rblt 1 3 7) := getH rfl
      have I1 : prog[1]? = some (.rblt 3 1 18) := getH rfl
      have I2 : prog[2]? = some (.rblt 2 4 29) := getH rfl
      have I3 : prog[3]? = some (.rblt 4 2 40) := getH rfl
      have I4 : prog[4]? = some (.rconst 4 1) := getH rfl
      have I5 : prog[5]? = some (.rconst 5 1) := getH rfl
      have I6 : prog[6]? = some .halt := getH rfl
      have len4 : (input p Λ).length = 4 := by rw [flen, n1]
      have hr : Reaches prog 6 (initState (input p Λ))
          (fun s => s.pc = 6 ∧ s.R 4 = 1 ∧ s.R 5 = 1) := by
        have start : initState (input p Λ)
            = ⟨0, fun i => (input p Λ).getD i 0, fun _ => 0⟩ := rfl
        rw [start]
        apply i_rblt_f I0 (by
          show ¬ (input p Λ).getD 1 0 < (input p Λ).getD 3 0
          rw [c13]; exact lt_irrefl _)
        apply i_rblt_f I1 (by
          show ¬ (input p Λ).getD 3 0 < (input p Λ).getD 1 0
          rw [c13]; exact lt_irrefl _)
        apply i_rblt_f I2 (by
          show ¬ (input p Λ).getD 2 0 < (input p Λ).getD 4 0
          rw [c24]; exact lt_irrefl _)
        apply i_rblt_f I3 (by
          show ¬ (input p Λ).getD 4 0 < (input p Λ).getD 2 0
          rw [c24]; exact lt_irrefl _)
        apply i_rconst I4
        apply i_rconst I5
        apply Reaches.done
        refine ⟨rfl, ?_, ?_⟩ <;> simp [Function.update_apply]
      obtain ⟨t, _, hh, _, r4, r5⟩ := halts _ ω _ _
        (fun s h => Or.inr (by rw [h.1]; exact I6)) hr
      refine ⟨t, hh, fun h => absurd h (by omega), [1], read t [1] ?_, ?_, ?_⟩
      · intro j hj
        rw [len4]
        simp only [List.length_singleton] at hj
        interval_cases j
        · simpa using r4
        · simpa using r5
      · have sub : ∀ a b : Fin n, a = b := by
          intro a b
          ext
          omega
        refine ⟨by simp, fun i i1 hi => by simp at hi; omega,
          fun a b h => absurd (sub a b) h, fun a b h => absurd (sub a b) h⟩
      · show 1 ≤ 11 * (n ^ 2 + 1)
        omega
  refine ⟨prog, prog_admissible, 11, ?_, 1000, by norm_num, 2, le_rfl, ?_⟩
  · intro n p hp Λ hΛ ω
    obtain ⟨t, h, _, R, h2, h3, h4⟩ := main n p hp Λ hΛ ω
    exact ⟨t, h, R, h2, h3, h4⟩
  · intro n hn p hp Λ hΛ ω t ht
    obtain ⟨t', h', hT, _⟩ := main n p hp Λ hΛ ω
    have tt : t = t' := by
      rcases Nat.lt_trichotomy t t' with h | h | h
      · exact absurd ht.1 (h'.2 t h)
      · exact h
      · exact absurd h'.1 (ht.2 t' h)
    obtain ⟨m, e, hm, he, hle⟩ := hT hn
    rw [tt]
    set L := log₂ n with hL
    have l2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have L1 : 1 ≤ L := by
      rw [hL]
      unfold log₂
      rw [le_div_iff₀ l2, one_mul]
      exact Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    -- the number of merge passes
    have eL : (e : ℝ) ≤ 4 * L := by
      set c := Nat.clog 2 n with hc
      have h1 : e ≤ 2 * c := by
        rw [he]
        apply Nat.clog_le_of_le_pow
        have : n ≤ 2 ^ c := Nat.le_pow_clog (by omega) n
        calc m ≤ n * n := hm
          _ ≤ 2 ^ c * 2 ^ c := Nat.mul_le_mul this this
          _ = 2 ^ (2 * c) := by rw [← pow_add]; congr 1; omega
      have h2 : (c : ℝ) ≤ L + 1 := by
        have cpos : 0 < c := Nat.clog_pos (by omega) (by omega)
        have lt : 2 ^ (c - 1) < n := by
          have := Nat.pow_pred_clog_lt_self (b := 2) (by omega) (x := n) (by omega)
          simpa [Nat.pred_eq_sub_one, ← hc] using this
        have lt' : ((2:ℝ)) ^ (c - 1) ≤ (n:ℝ) := by exact_mod_cast lt.le
        have := Real.log_le_log (by positivity) lt'
        rw [Real.log_pow] at this
        have : ((c - 1 : ℕ) : ℝ) ≤ L := by
          rw [hL]
          unfold log₂
          rw [le_div_iff₀ l2]
          exact this
        rw [Nat.cast_sub (by omega)] at this
        push_cast at this
        linarith
      have h3 : (e : ℝ) ≤ 2 * c := by exact_mod_cast h1
      linarith
    have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    have mn : (m : ℝ) ≤ (n:ℝ) * n := by exact_mod_cast hm
    have tle : (t' : ℝ) ≤ (T n m e : ℝ) := by exact_mod_cast hle
    have Teq : (T n m e : ℝ) = 20 * (n:ℝ)^2 + 30 * n + (e:ℝ) * (64 * m + 20) + 140 * m + 242 := by
      unfold T
      push_cast
      ring
    have nn : (4:ℝ) ≤ (n:ℝ)^2 := by nlinarith
    have nle : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith
    have em : (e:ℝ) * (64 * m + 20) ≤ 4 * L * (69 * (n:ℝ)^2) := by
      apply mul_le_mul eL _ (by positivity) (by linarith)
      nlinarith
    have big : (n:ℝ)^2 ≤ (n:ℝ)^2 * L := le_mul_of_one_le_right (by positivity) L1
    have e1 : 4 * L * (69 * (n:ℝ)^2) = 276 * ((n:ℝ)^2 * L) := by ring
    have e2 : 1000 * (n:ℝ)^2 * L = 1000 * ((n:ℝ)^2 * L) := by ring
    have m2 : (m:ℝ) ≤ (n:ℝ)^2 := by rw [sq]; exact mn
    rw [e2]
    linarith

end MinDilationTree.Sublinear.Supplement
end

theorem solution : type_of% @MinDilationTree.Sublinear.Supplement.chk_lemma_27 := @MinDilationTree.Sublinear.Supplement.chk_lemma_27
