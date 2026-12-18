-- Prove2me | solution 1 for LinTimeQEC.proposition_5_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:38:54.963923+00:00
-- url     : https://prove2.me/submissions/4e5eda9b-8898-435c-9118-f5ae1444f2c0

import Mathlib
import Definitions.hex_de.hex_a5.Def_LinTimeQEC_Pauli
import Definitions.hex_d8.hex_b4.Def_LinTimeQEC_Classical
import Definitions.hex_b8.hex_9e.Def_LinTimeQEC_ZGraph
import Definitions.hex_3e.hex_c4.Def_LinTimeQEC_Algorithms

set_option autoImplicit false

open LinTimeQEC

namespace C53

/-- size of a mux-tree block on `k` inputs -/
def bsz : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * bsz k + 3

lemma bsz_pos (k : ℕ) : 1 ≤ bsz k := by
  cases k <;> simp [bsz]

/-- gates of a block computing `f (L.map val)`, placed at absolute wire `off` -/
def block : (L : List ℕ) → (f : List Bool → Bool) → (off : ℕ) → List BGate
  | [], f, _ => [BGate.const (f [])]
  | a :: L, f, off =>
      block L (fun bs => f (true :: bs)) off ++
      block L (fun bs => f (false :: bs)) (off + bsz L.length) ++
      [BGate.op (fun x y => x && y) a (off + bsz L.length - 1),
       BGate.op (fun x y => !x && y) a (off + 2 * bsz L.length - 1),
       BGate.op (fun x y => x || y) (off + 2 * bsz L.length) (off + 2 * bsz L.length + 1)]

lemma block_length (L : List ℕ) (f : List Bool → Bool) (off : ℕ) :
    (block L f off).length = bsz L.length := by
  induction L generalizing f off with
  | nil => simp [block, bsz]
  | cons a L ih => simp [block, bsz, ih]; ring

def run (pre : List Bool) (gs : List BGate) : List Bool :=
  gs.foldl (fun vals g => vals ++ [g.val vals]) pre

lemma run_append (pre : List Bool) (g1 g2 : List BGate) :
    run pre (g1 ++ g2) = run (run pre g1) g2 := by
  simp [run, List.foldl_append]

lemma run_cons (pre : List Bool) (g : BGate) (gs : List BGate) :
    run pre (g :: gs) = run (pre ++ [g.val pre]) gs := by
  simp [run]

lemma run_nil (pre : List Bool) : run pre [] = pre := rfl

lemma run_eq (pre : List Bool) (gs : List BGate) : ∃ t, run pre gs = pre ++ t := by
  induction gs generalizing pre with
  | nil => exact ⟨[], by simp [run]⟩
  | cons g gs ih =>
    obtain ⟨t, ht⟩ := ih (pre ++ [g.val pre])
    exact ⟨[g.val pre] ++ t, by rw [run_cons, ht]; simp⟩

lemma run_length (pre : List Bool) (gs : List BGate) :
    (run pre gs).length = pre.length + gs.length := by
  induction gs generalizing pre with
  | nil => simp [run]
  | cons g gs ih => rw [run_cons, ih]; simp; ring

lemma run_prefix (pre : List Bool) (gs : List BGate) (w : ℕ) (hw : w < pre.length) :
    (run pre gs).getD w false = pre.getD w false := by
  obtain ⟨t, ht⟩ := run_eq pre gs
  rw [ht, List.getD_append _ _ _ _ hw]

lemma block_val (L : List ℕ) (f : List Bool → Bool) (off : ℕ) (pre : List Bool)
    (hpre : pre.length = off) (hL : ∀ w ∈ L, w < off) :
    (run pre (block L f off)).getD (off + bsz L.length - 1) false =
      f (L.map fun w => pre.getD w false) := by
  induction L generalizing f off pre with
  | nil =>
    show (run pre [BGate.const (f [])]).getD (off + 1 - 1) false = f []
    simp only [run, List.foldl_cons, List.foldl_nil, BGate.val]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    simp [hpre]
  | cons a L ih =>
    have ha : a < off := hL a (by simp)
    have hL' : ∀ w ∈ L, w < off := fun w hw => hL w (by simp [hw])
    set S := bsz L.length with hS
    have hS1 : 1 ≤ S := bsz_pos _
    set f1 : List Bool → Bool := fun bs => f (true :: bs) with hf1
    set f0 : List Bool → Bool := fun bs => f (false :: bs) with hf0
    set v1 := run pre (block L f1 off) with hv1
    set v2 := run v1 (block L f0 (off + S)) with hv2
    have hv1len : v1.length = off + S := by rw [hv1, run_length, block_length, hpre]
    have hv2len : v2.length = off + S + S := by rw [hv2, run_length, block_length, hv1len]
    have e1 : v1.getD (off + S - 1) false = f1 (L.map fun w => pre.getD w false) :=
      ih f1 off pre hpre hL'
    have e0' : v2.getD (off + S + S - 1) false = f0 (L.map fun w => v1.getD w false) :=
      ih f0 (off + S) v1 hv1len (fun w hw => by have := hL' w hw; omega)
    have hmap : (L.map fun w => v1.getD w false) = (L.map fun w => pre.getD w false) := by
      apply List.map_congr_left
      intro w hw
      exact run_prefix pre _ w (by rw [hpre]; exact hL' w hw)
    rw [hmap] at e0'
    have e1' : v2.getD (off + S - 1) false = f1 (L.map fun w => pre.getD w false) := by
      rw [hv2, run_prefix v1 _ _ (by omega)]; exact e1
    have eav1 : v1.getD a false = pre.getD a false := run_prefix pre _ a (by omega)
    have eav2 : v2.getD a false = pre.getD a false := by
      rw [hv2, run_prefix v1 _ _ (by omega)]; exact eav1
    have hblk : block (a :: L) f off = block L f1 off ++ block L f0 (off + S) ++
        [BGate.op (fun x y => x && y) a (off + S - 1),
         BGate.op (fun x y => !x && y) a (off + 2 * S - 1),
         BGate.op (fun x y => x || y) (off + 2 * S) (off + 2 * S + 1)] := rfl
    rw [hblk, run_append, run_append, ← hv1, ← hv2]
    simp only [run, List.foldl_cons, List.foldl_nil, BGate.val]
    have hlen : (List.length (a :: L)) = L.length + 1 := rfl
    rw [hlen]
    simp only [bsz]
    rw [← hS]
    have i1 : off + (2 * S + 3) - 1 = v2.length + 2 := by omega
    rw [i1]
    rw [List.getD_append_right _ _ _ _ (by simp only [List.length_append, List.length_singleton]; omega)]
    simp only [List.length_append, List.length_singleton]
    have i2 : v2.length + 2 - (v2.length + 1 + 1) = 0 := by omega
    rw [i2]
    simp only [List.getD_cons_zero]
    have g1 : (v2 ++ [v2.getD a false && v2.getD (off + S - 1) false] ++
        [!(v2 ++ [v2.getD a false && v2.getD (off + S - 1) false]).getD a false &&
          (v2 ++ [v2.getD a false && v2.getD (off + S - 1) false]).getD (off + 2 * S - 1) false]).getD
          (off + 2 * S) false = (v2.getD a false && v2.getD (off + S - 1) false) := by
      rw [List.getD_append _ _ _ _ (by simp only [List.length_append, List.length_singleton]; omega)]
      rw [List.getD_append_right _ _ _ _ (by omega)]
      have : off + 2 * S - v2.length = 0 := by omega
      rw [this]; simp
    have g2 : (v2 ++ [v2.getD a false && v2.getD (off + S - 1) false] ++
        [!(v2 ++ [v2.getD a false && v2.getD (off + S - 1) false]).getD a false &&
          (v2 ++ [v2.getD a false && v2.getD (off + S - 1) false]).getD (off + 2 * S - 1) false]).getD
          (off + 2 * S + 1) false =
        (!(v2.getD a false) && v2.getD (off + 2 * S - 1) false) := by
      rw [List.getD_append_right _ _ _ _ (by simp only [List.length_append, List.length_singleton]; omega)]
      have : off + 2 * S + 1 - (v2 ++ [v2.getD a false && v2.getD (off + S - 1) false]).length = 0 := by
        simp only [List.length_append, List.length_singleton]; omega
      rw [this]
      simp only [List.getD_cons_zero]
      rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
    rw [g1, g2]
    have i3 : off + 2 * S - 1 = off + S + S - 1 := by omega
    rw [i3, e0', e1', eav2]
    simp only [List.map_cons, hf1, hf0]
    cases pre.getD a false <;> simp

def drun (pre : List ℕ) (gs : List BGate) : List ℕ :=
  gs.foldl (fun ds g => ds ++ [g.depth ds]) pre

lemma drun_append (pre : List ℕ) (g1 g2 : List BGate) :
    drun pre (g1 ++ g2) = drun (drun pre g1) g2 := by
  simp [drun, List.foldl_append]

lemma drun_cons (pre : List ℕ) (g : BGate) (gs : List BGate) :
    drun pre (g :: gs) = drun (pre ++ [g.depth pre]) gs := by
  simp [drun]

lemma drun_eq (pre : List ℕ) (gs : List BGate) : ∃ t, drun pre gs = pre ++ t := by
  induction gs generalizing pre with
  | nil => exact ⟨[], by simp [drun]⟩
  | cons g gs ih =>
    obtain ⟨t, ht⟩ := ih (pre ++ [g.depth pre])
    exact ⟨[g.depth pre] ++ t, by rw [drun_cons, ht]; simp⟩

lemma drun_length (pre : List ℕ) (gs : List BGate) :
    (drun pre gs).length = pre.length + gs.length := by
  induction gs generalizing pre with
  | nil => simp [drun]
  | cons g gs ih => rw [drun_cons, ih]; simp; ring

lemma drun_prefix (pre : List ℕ) (gs : List BGate) (w : ℕ) (hw : w < pre.length) :
    (drun pre gs).getD w 0 = pre.getD w 0 := by
  obtain ⟨t, ht⟩ := drun_eq pre gs
  rw [ht, List.getD_append _ _ _ _ hw]

lemma block_depth (L : List ℕ) (f : List Bool → Bool) (off : ℕ) (pre : List ℕ) (d0 : ℕ)
    (hpre : pre.length = off) (hL : ∀ w ∈ L, w < off) (hd : ∀ w ∈ L, pre.getD w 0 ≤ d0) :
    (drun pre (block L f off)).getD (off + bsz L.length - 1) 0 ≤ d0 + 2 * L.length := by
  induction L generalizing f off pre with
  | nil =>
    show (drun pre [BGate.const (f [])]).getD (off + 1 - 1) 0 ≤ d0 + 2 * 0
    simp only [drun, List.foldl_cons, List.foldl_nil, BGate.depth]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    simp [hpre]
  | cons a L ih =>
    have ha : a < off := hL a (by simp)
    have hda : pre.getD a 0 ≤ d0 := hd a (by simp)
    have hL' : ∀ w ∈ L, w < off := fun w hw => hL w (by simp [hw])
    have hd' : ∀ w ∈ L, pre.getD w 0 ≤ d0 := fun w hw => hd w (by simp [hw])
    set S := bsz L.length with hS
    have hS1 : 1 ≤ S := bsz_pos _
    set f1 : List Bool → Bool := fun bs => f (true :: bs) with hf1
    set f0 : List Bool → Bool := fun bs => f (false :: bs) with hf0
    set v1 := drun pre (block L f1 off) with hv1
    set v2 := drun v1 (block L f0 (off + S)) with hv2
    have hv1len : v1.length = off + S := by rw [hv1, drun_length, block_length, hpre]
    have hv2len : v2.length = off + S + S := by rw [hv2, drun_length, block_length, hv1len]
    have e1 : v1.getD (off + S - 1) 0 ≤ d0 + 2 * L.length := ih f1 off pre hpre hL' hd'
    have e0 : v2.getD (off + S + S - 1) 0 ≤ d0 + 2 * L.length := by
      apply ih f0 (off + S) v1 hv1len (fun w hw => by have := hL' w hw; omega)
      intro w hw
      rw [hv1, drun_prefix pre _ w (by rw [hpre]; exact hL' w hw)]
      exact hd' w hw
    have e1' : v2.getD (off + S - 1) 0 ≤ d0 + 2 * L.length := by
      rw [hv2, drun_prefix v1 _ _ (by omega)]; exact e1
    have eav2 : v2.getD a 0 ≤ d0 := by
      rw [hv2, drun_prefix v1 _ _ (by omega), hv1, drun_prefix pre _ _ (by omega)]; exact hda
    have hblk : block (a :: L) f off = block L f1 off ++ block L f0 (off + S) ++
        [BGate.op (fun x y => x && y) a (off + S - 1),
         BGate.op (fun x y => !x && y) a (off + 2 * S - 1),
         BGate.op (fun x y => x || y) (off + 2 * S) (off + 2 * S + 1)] := rfl
    rw [hblk, drun_append, drun_append, ← hv1, ← hv2]
    simp only [drun, List.foldl_cons, List.foldl_nil, BGate.depth]
    have hlen : (List.length (a :: L)) = L.length + 1 := rfl
    rw [hlen]
    simp only [bsz]
    rw [← hS]
    have i1 : off + (2 * S + 3) - 1 = v2.length + 2 := by omega
    rw [i1]
    rw [List.getD_append_right _ _ _ _ (by simp only [List.length_append, List.length_singleton]; omega)]
    simp only [List.length_append, List.length_singleton]
    have i2 : v2.length + 2 - (v2.length + 1 + 1) = 0 := by omega
    rw [i2]
    simp only [List.getD_cons_zero]
    rw [List.getD_append _ _ _ _ (by simp only [List.length_append, List.length_singleton]; omega)]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    rw [List.getD_append_right _ _ _ _ (by simp only [List.length_append, List.length_singleton]; omega)]
    have i4 : off + 2 * S - v2.length = 0 := by omega
    have i5 : off + 2 * S + 1 - (v2.length + 1) = 0 := by omega
    simp only [List.length_append, List.length_singleton, i4, i5, List.getD_cons_zero]
    rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
    have i3 : off + 2 * S - 1 = off + S + S - 1 := by omega
    rw [i3]
    have := e0
    have := e1'
    have := eav2
    simp only [Nat.max_def]
    split_ifs <;> omega

/-- All gates read only earlier wires. -/
def AllWF (gs : List BGate) (off : ℕ) : Prop := ∀ (k : ℕ) (hk : k < gs.length), (gs[k]).WF (off + k)

lemma AllWF_append (g1 g2 : List BGate) (off : ℕ) (h1 : AllWF g1 off) (h2 : AllWF g2 (off + g1.length)) :
    AllWF (g1 ++ g2) off := by
  intro k hk
  by_cases hk1 : k < g1.length
  · rw [List.getElem_append_left hk1]; exact h1 k hk1
  · push_neg at hk1
    rw [List.getElem_append_right hk1]
    have hk2 : k - g1.length < g2.length := by simp at hk; omega
    have := h2 (k - g1.length) hk2
    have e : off + g1.length + (k - g1.length) = off + k := by omega
    rw [e] at this; exact this

lemma block_wf (L : List ℕ) (f : List Bool → Bool) (off : ℕ) (hL : ∀ w ∈ L, w < off) :
    AllWF (block L f off) off := by
  induction L generalizing f off with
  | nil =>
    intro k hk
    simp [block] at hk
    subst hk
    simp [block, BGate.WF]
  | cons a L ih =>
    have ha : a < off := hL a (by simp)
    have hL' : ∀ w ∈ L, w < off := fun w hw => hL w (by simp [hw])
    have hS1 : 1 ≤ bsz L.length := bsz_pos _
    show AllWF (block L (fun bs => f (true :: bs)) off ++ block L (fun bs => f (false :: bs)) (off + bsz L.length) ++
        [BGate.op (fun x y => x && y) a (off + bsz L.length - 1),
         BGate.op (fun x y => !x && y) a (off + 2 * bsz L.length - 1),
         BGate.op (fun x y => x || y) (off + 2 * bsz L.length) (off + 2 * bsz L.length + 1)]) off
    apply AllWF_append
    · apply AllWF_append
      · exact ih _ off hL'
      · rw [block_length]
        exact ih _ (off + bsz L.length) (fun w hw => by have := hL' w hw; omega)
    · simp only [List.length_append, block_length]
      intro k hk
      simp only [List.length_cons, List.length_nil] at hk
      interval_cases k <;> simp [BGate.WF] <;> omega


abbrev Task := List ℕ × (List Bool → Bool)

def blocks : List Task → ℕ → List BGate
  | [], _ => []
  | t :: ts, off => block t.1 t.2 off ++ blocks ts (off + bsz t.1.length)

def bouts : List Task → ℕ → List ℕ
  | [], _ => []
  | t :: ts, off => (off + bsz t.1.length - 1) :: bouts ts (off + bsz t.1.length)

lemma bouts_length (ts : List Task) (off : ℕ) : (bouts ts off).length = ts.length := by
  induction ts generalizing off with
  | nil => rfl
  | cons t ts ih => simp [bouts, ih]

lemma blocks_length (ts : List Task) (off : ℕ) :
    (blocks ts off).length = (ts.map fun t => bsz t.1.length).sum := by
  induction ts generalizing off with
  | nil => rfl
  | cons t ts ih => simp [blocks, ih, block_length]

lemma bouts_lt (ts : List Task) (off : ℕ) :
    ∀ o ∈ bouts ts off, o < off + (blocks ts off).length := by
  induction ts generalizing off with
  | nil => simp [bouts]
  | cons t ts ih =>
    intro o ho
    simp only [bouts, List.mem_cons] at ho
    have h1 := bsz_pos t.1.length
    simp only [blocks, List.length_append, block_length]
    rcases ho with rfl | ho
    · omega
    · have := ih _ o ho; omega

lemma blocks_val (ts : List Task) (off : ℕ) (pre : List Bool) (hpre : pre.length = off)
    (hL : ∀ t ∈ ts, ∀ w ∈ t.1, w < off) :
    ∀ k < ts.length, (run pre (blocks ts off)).getD ((bouts ts off).getD k 0) false =
      (ts.getD k ([], fun _ => false)).2 ((ts.getD k ([], fun _ => false)).1.map fun w => pre.getD w false) := by
  induction ts generalizing off pre with
  | nil => intro k hk; simp at hk
  | cons t ts ih =>
    intro k hk
    have ht : ∀ w ∈ t.1, w < off := hL t (by simp)
    have hts : ∀ t' ∈ ts, ∀ w ∈ t'.1, w < off := fun t' h' => hL t' (by simp [h'])
    have h1 := bsz_pos t.1.length
    set v1 := run pre (block t.1 t.2 off) with hv1
    have hv1len : v1.length = off + bsz t.1.length := by rw [hv1, run_length, block_length, hpre]
    simp only [blocks, bouts, run_append]
    rw [← hv1]
    cases k with
    | zero =>
      simp only [List.getD_cons_zero]
      rw [run_prefix v1 _ _ (by omega)]
      exact block_val t.1 t.2 off pre hpre ht
    | succ k =>
      simp only [List.getD_cons_succ]
      have hk' : k < ts.length := by simp at hk; omega
      rw [ih (off + bsz t.1.length) v1 hv1len (fun t' h' w hw => by have := hts t' h' w hw; omega) k hk']
      have hmem : ts.getD k ([], fun _ => false) ∈ ts := by
        rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem _
      have hm : List.map (fun w => v1.getD w false) (ts.getD k ([], fun _ => false)).1 =
          List.map (fun w => pre.getD w false) (ts.getD k ([], fun _ => false)).1 :=
        List.map_congr_left (fun w hw => run_prefix pre _ w (by rw [hpre]; exact hts _ hmem w hw))
      rw [hm]

lemma blocks_depth (ts : List Task) (off : ℕ) (pre : List ℕ) (d0 K : ℕ) (hpre : pre.length = off)
    (hL : ∀ t ∈ ts, ∀ w ∈ t.1, w < off) (hd : ∀ t ∈ ts, ∀ w ∈ t.1, pre.getD w 0 ≤ d0)
    (hK : ∀ t ∈ ts, t.1.length ≤ K) :
    ∀ k < ts.length, (drun pre (blocks ts off)).getD ((bouts ts off).getD k 0) 0 ≤ d0 + 2 * K := by
  induction ts generalizing off pre with
  | nil => intro k hk; simp at hk
  | cons t ts ih =>
    intro k hk
    have ht : ∀ w ∈ t.1, w < off := hL t (by simp)
    have hts : ∀ t' ∈ ts, ∀ w ∈ t'.1, w < off := fun t' h' => hL t' (by simp [h'])
    have h1 := bsz_pos t.1.length
    set v1 := drun pre (block t.1 t.2 off) with hv1
    have hv1len : v1.length = off + bsz t.1.length := by rw [hv1, drun_length, block_length, hpre]
    simp only [blocks, bouts, drun_append]
    rw [← hv1]
    cases k with
    | zero =>
      simp only [List.getD_cons_zero]
      rw [drun_prefix v1 _ _ (by omega)]
      have hb := block_depth t.1 t.2 off pre d0 hpre ht (hd t (by simp))
      rw [← hv1] at hb
      have := hK t (by simp)
      omega
    | succ k =>
      simp only [List.getD_cons_succ]
      have hk' : k < ts.length := by simp at hk; omega
      apply ih (off + bsz t.1.length) v1 hv1len (fun t' h' w hw => by have := hts t' h' w hw; omega)
        _ (fun t' h' => hK t' (by simp [h'])) k hk'
      intro t' h' w hw
      rw [hv1, drun_prefix pre _ w (by rw [hpre]; exact hts t' h' w hw)]
      exact hd t' (by simp [h']) w hw

lemma blocks_wf (ts : List Task) (off : ℕ) (hL : ∀ t ∈ ts, ∀ w ∈ t.1, w < off) :
    AllWF (blocks ts off) off := by
  induction ts generalizing off with
  | nil => intro k hk; simp [blocks] at hk
  | cons t ts ih =>
    simp only [blocks]
    apply AllWF_append
    · exact block_wf t.1 t.2 off (hL t (by simp))
    · rw [block_length]
      apply ih
      intro t' h' w hw
      have := hL t' (by simp [h']) w hw
      omega


variable {n m : ℕ}

instance decQ1 (G : ZGraph n m) (w : Fin m → ZMod 2) (j : Fin n) : Decidable (G.qualR1 w j) := by
  unfold ZGraph.qualR1; infer_instance

instance decQ2 (G : ZGraph n m) (w : Fin m → ZMod 2) (r : Fin m) : Decidable (G.qualR2 w r) := by
  unfold ZGraph.qualR2; infer_instance

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

def thr (bs : List Bool) : Bool := decide (bs.count false < bs.count true)
def xr (bs : List Bool) : Bool := decide (bs.count true % 2 = 1)

lemma card_len (Q : Fin m → Prop) [DecidablePred Q] :
    (Finset.univ.filter Q).card = ((List.finRange m).filter (fun x => decide (Q x))).length := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _), List.toFinset_filter,
    List.toFinset_finRange]
  simp

def Nd (G : ZGraph n m) (r : Fin m) : List ℕ :=
  ((List.finRange m).filter (fun ℓ => G.d ℓ r)).map Fin.val
def Nb (G : ZGraph n m) (j : Fin n) : List ℕ :=
  ((List.finRange m).filter (fun ℓ => G.b j ℓ)).map Fin.val
def T12 (G : ZGraph n m) : List Task :=
  (List.finRange m).map (fun r => (Nd G r, thr)) ++ (List.finRange n).map (fun j => (Nb G j, thr))
def off3 (G : ZGraph n m) : ℕ := m + (blocks (T12 G) m).length
def W (G : ZGraph n m) (r : Fin m) : ℕ := (bouts (T12 G) m).getD r.val 0
def W' (G : ZGraph n m) (j : Fin n) : ℕ := (bouts (T12 G) m).getD (m + j.val) 0
def Na (G : ZGraph n m) (i : Fin n) : List ℕ :=
  ((List.finRange m).filter (fun r => G.a i r)).map (W G) ++ [W' G i]
def T3 (G : ZGraph n m) : List Task := (List.finRange n).map (fun i => (Na G i, xr))
def gts (G : ZGraph n m) : List BGate := blocks (T12 G) m ++ blocks (T3 G) (off3 G)
def ots (G : ZGraph n m) : List ℕ := bouts (T3 G) (off3 G)

lemma T12_length (G : ZGraph n m) : (T12 G).length = m + n := by simp [T12]

lemma T12_inputs (G : ZGraph n m) : ∀ t ∈ T12 G, ∀ w ∈ t.1, w < m := by
  intro t ht w hw
  simp only [T12, List.mem_append, List.mem_map, List.mem_finRange, true_and] at ht
  rcases ht with ⟨r, rfl⟩ | ⟨j, rfl⟩
  · simp only [Nd, List.mem_map] at hw
    obtain ⟨ℓ, _, rfl⟩ := hw; exact ℓ.isLt
  · simp only [Nb, List.mem_map] at hw
    obtain ⟨ℓ, _, rfl⟩ := hw; exact ℓ.isLt

lemma bouts_mem_lt (G : ZGraph n m) (k : ℕ) (hk : k < m + n) : (bouts (T12 G) m).getD k 0 < off3 G := by
  have hl : k < (bouts (T12 G) m).length := by rw [bouts_length, T12_length]; exact hk
  rw [List.getD_eq_getElem _ _ hl]
  exact bouts_lt (T12 G) m _ (List.getElem_mem _)

lemma T3_refs (G : ZGraph n m) : ∀ t ∈ T3 G, ∀ w ∈ t.1, w < off3 G := by
  intro t ht w hw
  simp only [T3, List.mem_map, List.mem_finRange, true_and] at ht
  obtain ⟨i, rfl⟩ := ht
  simp only [Na, List.mem_append, List.mem_map, List.mem_singleton] at hw
  rcases hw with ⟨r, _, rfl⟩ | rfl
  · exact bouts_mem_lt G r.val (by omega)
  · exact bouts_mem_lt G (m + i.val) (by omega)

def circ (G : ZGraph n m) : BoolCircuit where
  nIn := m
  gates := gts G
  outs := ots G
  wf := by
    have h := AllWF_append (blocks (T12 G) m) (blocks (T3 G) (off3 G)) m
      (blocks_wf (T12 G) m (T12_inputs G)) (blocks_wf (T3 G) (off3 G) (T3_refs G))
    exact h
  outs_lt := by
    intro o ho
    have := bouts_lt (T3 G) (off3 G) o ho
    simp only [gts, List.length_append, off3] at this ⊢
    omega


lemma init_getD (σz : Fin m → ZMod 2) (ℓ : Fin m) :
    (List.ofFn fun i : Fin m => (toBits σz).getD i false).getD ℓ.val false = decide (σz ℓ = 1) := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp [toBits]

lemma T12_getD_r (G : ZGraph n m) (r : Fin m) :
    (T12 G).getD r.val ([], fun _ => false) = (Nd G r, thr) := by
  rw [List.getD_eq_getElem _ _ (by rw [T12_length]; omega)]
  simp only [T12]
  rw [List.getElem_append_left (by simp)]
  simp

lemma T12_getD_j (G : ZGraph n m) (j : Fin n) :
    (T12 G).getD (m + j.val) ([], fun _ => false) = (Nb G j, thr) := by
  rw [List.getD_eq_getElem _ _ (by rw [T12_length]; omega)]
  simp only [T12]
  rw [List.getElem_append_right (by simp)]
  simp

lemma T3_getD (G : ZGraph n m) (i : Fin n) :
    (T3 G).getD i.val ([], fun _ => false) = (Na G i, xr) := by
  rw [List.getD_eq_getElem _ _ (by simp [T3])]
  simp [T3]

lemma count_map_true {α : Type} (l : List α) (p : α → Bool) :
    (l.map p).count true = (l.filter p).length := by
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  congr 1
  apply List.filter_congr
  intro x _
  simp

lemma count_map_false {α : Type} (l : List α) (p : α → Bool) :
    (l.map p).count false = (l.filter (fun x => !p x)).length := by
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  congr 1
  apply List.filter_congr
  intro x _
  cases h : p x <;> simp [h]

lemma thr_d (G : ZGraph n m) (σz : Fin m → ZMod 2) (r : Fin m) :
    thr ((Nd G r).map fun w => (List.ofFn fun i : Fin m => (toBits σz).getD i false).getD w false) =
      decide (G.qualR2 σz r) := by
  have e : ((Nd G r).map fun w => (List.ofFn fun i : Fin m => (toBits σz).getD i false).getD w false) =
      ((List.finRange m).filter (fun ℓ => G.d ℓ r)).map (fun ℓ => decide (σz ℓ = 1)) := by
    simp only [Nd, List.map_map]
    apply List.map_congr_left
    intro ℓ _
    exact init_getD σz ℓ
  rw [e]
  unfold thr
  rw [decide_eq_decide]
  unfold ZGraph.qualR2
  rw [count_map_true, count_map_false, List.filter_filter, List.filter_filter, card_len, card_len]
  have e1 : (List.filter (fun a => !decide (σz a = 1) && G.d a r) (List.finRange m)) =
      (List.filter (fun x => decide (G.d x r = true ∧ σz x = 0)) (List.finRange m)) := by
    apply List.filter_congr; intro ℓ _
    rcases zmod2_cases (σz ℓ) with h | h <;> simp [h, Bool.and_comm]
  have e2 : (List.filter (fun a => decide (σz a = 1) && G.d a r) (List.finRange m)) =
      (List.filter (fun x => decide (G.d x r = true ∧ σz x = 1)) (List.finRange m)) := by
    apply List.filter_congr; intro ℓ _
    rcases zmod2_cases (σz ℓ) with h | h <;> simp [h, Bool.and_comm]
  rw [e1, e2]


lemma thr_b (G : ZGraph n m) (σz : Fin m → ZMod 2) (j : Fin n) :
    thr ((Nb G j).map fun w => (List.ofFn fun i : Fin m => (toBits σz).getD i false).getD w false) =
      decide (G.qualR1 σz j) := by
  have e : ((Nb G j).map fun w => (List.ofFn fun i : Fin m => (toBits σz).getD i false).getD w false) =
      ((List.finRange m).filter (fun ℓ => G.b j ℓ)).map (fun ℓ => decide (σz ℓ = 1)) := by
    simp only [Nb, List.map_map]
    apply List.map_congr_left
    intro ℓ _
    exact init_getD σz ℓ
  rw [e]
  unfold thr
  rw [decide_eq_decide]
  unfold ZGraph.qualR1
  rw [count_map_true, count_map_false, List.filter_filter, List.filter_filter, card_len, card_len]
  have e1 : (List.filter (fun a => !decide (σz a = 1) && G.b j a) (List.finRange m)) =
      (List.filter (fun x => decide (G.b j x = true ∧ σz x = 0)) (List.finRange m)) := by
    apply List.filter_congr; intro ℓ _
    rcases zmod2_cases (σz ℓ) with h | h <;> simp [h, Bool.and_comm]
  have e2 : (List.filter (fun a => decide (σz a = 1) && G.b j a) (List.finRange m)) =
      (List.filter (fun x => decide (G.b j x = true ∧ σz x = 1)) (List.finRange m)) := by
    apply List.filter_congr; intro ℓ _
    rcases zmod2_cases (σz ℓ) with h | h <;> simp [h, Bool.and_comm]
  rw [e1, e2]

lemma zmod2_natCast_eq_one (k : ℕ) : (k : ZMod 2) = 1 ↔ k % 2 = 1 := by
  rw [← ZMod.natCast_mod k 2]
  have : k % 2 < 2 := Nat.mod_lt _ (by norm_num)
  interval_cases (k % 2) <;> decide

lemma xr_sem (G : ZGraph n m) (σz : Fin m → ZMod 2) (i : Fin n) :
    xr (((List.finRange m).filter (fun r => G.a i r)).map (fun r => decide (G.qualR2 σz r)) ++
        [decide (G.qualR1 σz i)]) = decide ((G.alg3 σz).2.2 i = 1) := by
  unfold xr
  rw [decide_eq_decide, List.count_append, count_map_true, List.filter_filter]
  have hc : (List.filter (fun a => decide (G.qualR2 σz a) && G.a i a) (List.finRange m)).length =
      (Finset.univ.filter fun r => G.a i r = true ∧ G.qualR2 σz r).card := by
    rw [card_len]
    congr 1
    apply List.filter_congr
    intro r _
    by_cases h1 : G.a i r = true <;> by_cases h2 : G.qualR2 σz r <;> simp [h1, h2]
  rw [hc]
  have hv : (G.alg3 σz).2.2 i =
      ((Finset.univ.filter fun r => G.a i r = true ∧ G.qualR2 σz r).card : ZMod 2) +
        (if G.qualR1 σz i then 1 else 0) := by
    simp only [ZGraph.alg3, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, ZGraph.A]
    congr 1
    · rw [Finset.card_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro r _
      by_cases h1 : G.a i r = true <;> by_cases h2 : G.qualR2 σz r <;> simp [h1, h2, bitOf]
    · by_cases h : G.qualR1 σz i <;> simp [h]
  rw [hv]
  by_cases h : G.qualR1 σz i
  · simp only [h, decide_true, if_true]
    rw [show List.count true [true] = 1 by rfl]
    rw [← zmod2_natCast_eq_one]
    push_cast
    rfl
  · simp only [h, decide_false, if_false]
    rw [show List.count true [false] = 0 by rfl, add_zero, add_zero]
    rw [← zmod2_natCast_eq_one]


lemma circ_eval (G : ZGraph n m) (σz : Fin m → ZMod 2) :
    (circ G).eval (toBits σz) = toBits (G.alg3 σz).2.2 := by
  set init := (List.ofFn fun i : Fin m => (toBits σz).getD i false) with hinit
  have hinitlen : init.length = m := by simp [hinit]
  set pre3 := run init (blocks (T12 G) m) with hpre3
  have hpre3len : pre3.length = off3 G := by
    rw [hpre3, run_length, hinitlen]; rfl
  have hval : (circ G).values (toBits σz) = run pre3 (blocks (T3 G) (off3 G)) := by
    show run init (gts G) = _
    rw [gts, run_append]
  -- layer 1/2 values
  have hW : ∀ r : Fin m, pre3.getD (W G r) false = decide (G.qualR2 σz r) := by
    intro r
    have := blocks_val (T12 G) m init hinitlen (T12_inputs G) r.val (by rw [T12_length]; omega)
    rw [T12_getD_r] at this
    simp only at this
    rw [W, ← hpre3] at *
    rw [this, thr_d]
  have hW' : ∀ j : Fin n, pre3.getD (W' G j) false = decide (G.qualR1 σz j) := by
    intro j
    have := blocks_val (T12 G) m init hinitlen (T12_inputs G) (m + j.val) (by rw [T12_length]; omega)
    rw [T12_getD_j] at this
    simp only at this
    rw [W', ← hpre3] at *
    rw [this, thr_b]
  unfold BoolCircuit.eval
  rw [hval]
  apply List.ext_getElem
  · simp [circ, ots, bouts_length, T3, toBits]
  · intro k h1 h2
    have hk : k < n := by simpa [circ, ots, bouts_length, T3] using h1
    rw [List.getElem_map]
    have ho : (circ G).outs[k]'(by simpa using h1) = (bouts (T3 G) (off3 G)).getD k 0 := by
      rw [List.getD_eq_getElem _ _ (by rw [bouts_length]; simp [T3]; exact hk)]
      rfl
    rw [ho]
    have hb := blocks_val (T3 G) (off3 G) pre3 hpre3len (T3_refs G) k (by simp [T3]; exact hk)
    have hT3 := T3_getD G ⟨k, hk⟩
    simp only at hT3
    rw [hT3] at hb
    simp only at hb
    rw [hb]
    simp only [Na, List.map_append, List.map_map, List.map_cons, List.map_nil]
    have hm : List.map ((fun w => pre3.getD w false) ∘ W G)
        (List.filter (fun r => G.a ⟨k, hk⟩ r) (List.finRange m)) =
        List.map (fun r => decide (G.qualR2 σz r)) (List.filter (fun r => G.a ⟨k, hk⟩ r) (List.finRange m)) := by
      apply List.map_congr_left
      intro r _
      exact hW r
    rw [hm, hW' ⟨k, hk⟩, xr_sem]
    simp [toBits]


lemma len_filter_eq (Q : Fin m → Bool) :
    ((List.finRange m).filter Q).length = (Finset.univ.filter fun x => Q x = true).card := by
  rw [card_len]
  congr 1
  apply List.filter_congr
  intro x _
  simp

lemma len_Nd (G : ZGraph n m) (Δ1 Δ2 : ℕ) (hdeg : G.HasDegrees Δ1 Δ2) (r : Fin m) :
    (Nd G r).length = Δ2 := by
  simp only [Nd, List.length_map]
  rw [len_filter_eq (fun ℓ => G.d ℓ r)]
  exact hdeg.2.2.2.2.2 r

lemma len_Nb (G : ZGraph n m) (Δ1 Δ2 : ℕ) (hdeg : G.HasDegrees Δ1 Δ2) (j : Fin n) :
    (Nb G j).length = Δ1 := by
  simp only [Nb, List.length_map]
  rw [len_filter_eq (fun ℓ => G.b j ℓ)]
  exact hdeg.2.2.1 j

lemma len_Na (G : ZGraph n m) (Δ1 Δ2 : ℕ) (hdeg : G.HasDegrees Δ1 Δ2) (i : Fin n) :
    (Na G i).length = Δ1 + 1 := by
  simp only [Na, List.length_append, List.length_map, List.length_singleton]
  rw [len_filter_eq (fun r => G.a i r)]
  rw [hdeg.1 i]

lemma foldr_max_le (l : List ℕ) (B : ℕ) (h : ∀ x ∈ l, x ≤ B) : l.foldr max 0 ≤ B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

lemma circ_depth (G : ZGraph n m) (Δ1 Δ2 : ℕ) (hdeg : G.HasDegrees Δ1 Δ2) :
    (circ G).depth ≤ 2 * (Δ1 + Δ2) + 2 * (Δ1 + 1) := by
  set dinit := List.replicate m 0 with hdinit
  have hdinitlen : dinit.length = m := by simp [hdinit]
  set dpre3 := drun dinit (blocks (T12 G) m) with hdpre3
  have hdpre3len : dpre3.length = off3 G := by rw [hdpre3, drun_length, hdinitlen]; rfl
  have hK12 : ∀ t ∈ T12 G, t.1.length ≤ Δ1 + Δ2 := by
    intro t ht
    simp only [T12, List.mem_append, List.mem_map, List.mem_finRange, true_and] at ht
    rcases ht with ⟨r, rfl⟩ | ⟨j, rfl⟩
    · simp only; rw [len_Nd G Δ1 Δ2 hdeg r]; omega
    · simp only; rw [len_Nb G Δ1 Δ2 hdeg j]; omega
  have hd0 : ∀ t ∈ T12 G, ∀ w ∈ t.1, dinit.getD w 0 ≤ 0 := by
    intro t _ w _
    simp [hdinit, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> simp
  have hDk : ∀ k < m + n, dpre3.getD ((bouts (T12 G) m).getD k 0) 0 ≤ 2 * (Δ1 + Δ2) := by
    intro k hk
    have := blocks_depth (T12 G) m dinit 0 (Δ1 + Δ2) hdinitlen (T12_inputs G) hd0 hK12 k
      (by rw [T12_length]; exact hk)
    rw [← hdpre3] at this
    omega
  have hK3 : ∀ t ∈ T3 G, t.1.length ≤ Δ1 + 1 := by
    intro t ht
    simp only [T3, List.mem_map, List.mem_finRange, true_and] at ht
    obtain ⟨i, rfl⟩ := ht
    simp only; rw [len_Na G Δ1 Δ2 hdeg i]
  have hd3 : ∀ t ∈ T3 G, ∀ w ∈ t.1, dpre3.getD w 0 ≤ 2 * (Δ1 + Δ2) := by
    intro t ht w hw
    simp only [T3, List.mem_map, List.mem_finRange, true_and] at ht
    obtain ⟨i, rfl⟩ := ht
    simp only [Na, List.mem_append, List.mem_map, List.mem_singleton] at hw
    rcases hw with ⟨r, _, rfl⟩ | rfl
    · exact hDk r.val (by omega)
    · exact hDk (m + i.val) (by omega)
  have hwd : (circ G).wireDepths = drun dpre3 (blocks (T3 G) (off3 G)) := by
    show drun dinit (gts G) = _
    rw [gts, drun_append]
  unfold BoolCircuit.depth
  rw [hwd]
  apply foldr_max_le
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨o, ho, rfl⟩ := hx
  have ho' : o ∈ bouts (T3 G) (off3 G) := ho
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ho'
  have hk' : k < (T3 G).length := by rw [bouts_length] at hk; exact hk
  rw [← List.getD_eq_getElem _ 0 hk]
  exact blocks_depth (T3 G) (off3 G) dpre3 (2 * (Δ1 + Δ2)) (Δ1 + 1) hdpre3len (T3_refs G) hd3 hK3 k hk'

lemma circ_size (G : ZGraph n m) (Δ1 Δ2 : ℕ) (hdeg : G.HasDegrees Δ1 Δ2) :
    (circ G).size ≤ (n + m) * (bsz Δ1 + bsz Δ2 + bsz (Δ1 + 1)) := by
  show (gts G).length ≤ _
  simp only [gts, List.length_append, blocks_length]
  have h1 : ((T12 G).map fun t => bsz t.1.length).sum ≤ (m + n) * (bsz Δ1 + bsz Δ2) := by
    have := List.sum_le_card_nsmul ((T12 G).map fun t => bsz t.1.length) (bsz Δ1 + bsz Δ2) (by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      simp only [T12, List.mem_append, List.mem_map, List.mem_finRange, true_and] at ht
      rcases ht with ⟨r, rfl⟩ | ⟨j, rfl⟩
      · simp only; rw [len_Nd G Δ1 Δ2 hdeg r]; omega
      · simp only; rw [len_Nb G Δ1 Δ2 hdeg j]; omega)
    simpa [T12_length] using this
  have h2 : ((T3 G).map fun t => bsz t.1.length).sum ≤ n * bsz (Δ1 + 1) := by
    have := List.sum_le_card_nsmul ((T3 G).map fun t => bsz t.1.length) (bsz (Δ1 + 1)) (by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      simp only [T3, List.mem_map, List.mem_finRange, true_and] at ht
      obtain ⟨i, rfl⟩ := ht
      simp only; rw [len_Na G Δ1 Δ2 hdeg i])
    simpa [T3] using this
  nlinarith

end C53

open C53 in
theorem solution53c (Δ1 Δ2 : ℕ) (ρ : ℝ) :
    ∃ C : ℝ, ∀ (n m : ℕ), (n : ℝ) = ρ * m → ∀ G : ZGraph n m, G.HasDegrees Δ1 Δ2 →
      ∃ Φ : BoolCircuit, (Φ.depth : ℝ) ≤ C ∧ (Φ.size : ℝ) ≤ C * (n + m) ∧
        ∀ σz : Fin m → ZMod 2, Φ.eval (toBits σz) = toBits (G.alg3 σz).2.2 := by
  refine ⟨((2 * (Δ1 + Δ2) + 2 * (Δ1 + 1) + (bsz Δ1 + bsz Δ2 + bsz (Δ1 + 1)) : ℕ) : ℝ), ?_⟩
  intro n m _ G hdeg
  refine ⟨circ G, ?_, ?_, circ_eval G⟩
  · have := circ_depth G Δ1 Δ2 hdeg
    have h' : (circ G).depth ≤ 2 * (Δ1 + Δ2) + 2 * (Δ1 + 1) + (bsz Δ1 + bsz Δ2 + bsz (Δ1 + 1)) := by omega
    exact_mod_cast h'
  · have := circ_size G Δ1 Δ2 hdeg
    have h' : (circ G).size ≤ (2 * (Δ1 + Δ2) + 2 * (Δ1 + 1) + (bsz Δ1 + bsz Δ2 + bsz (Δ1 + 1))) * (n + m) := by
      nlinarith
    have h'' : ((circ G).size : ℝ) ≤ ((2 * (Δ1 + Δ2) + 2 * (Δ1 + 1) + (bsz Δ1 + bsz Δ2 + bsz (Δ1 + 1)) : ℕ) : ℝ) * ((n + m : ℕ) : ℝ) := by
      exact_mod_cast h'
    push_cast at h'' ⊢
    linarith

/-- **Proposition 5.3** (arXiv:2603.04543v2, p. 28). The parallel error-reduction algorithm for
X errors (Algorithm 3) may be run in constant depth and with a linear total number of gates:
for fixed degrees and ratio `ρ = n/m` there is `C` such that for every Z-graph with these
degrees a Boolean circuit of fan-in two, depth `≤ C` and size `≤ C (n + m)` computes
`σz ↦ X̃Res`. -/
theorem solution (Δ1 Δ2 : ℕ) (ρ : ℝ) :
    ∃ C : ℝ, ∀ (n m : ℕ), (n : ℝ) = ρ * m → ∀ G : ZGraph n m, G.HasDegrees Δ1 Δ2 →
      ∃ Φ : BoolCircuit, (Φ.depth : ℝ) ≤ C ∧ (Φ.size : ℝ) ≤ C * (n + m) ∧
        ∀ σz : Fin m → ZMod 2, Φ.eval (toBits σz) = toBits (G.alg3 σz).2.2 :=
  solution53c Δ1 Δ2 ρ
