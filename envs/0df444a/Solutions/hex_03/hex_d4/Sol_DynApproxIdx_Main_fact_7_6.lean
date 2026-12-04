-- Prove2me | solution 1 for DynApproxIdx.Main.fact_7_6
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T10:31:17.639483+00:00
-- url     : https://prove2.me/submissions/b0d6f83d-1e95-49d8-87c4-b07cf70e6a4b

import Mathlib
import Definitions.hex_ea.hex_a6.Def_PMEdits_Main_Strings

open PMEdits.Main

/-- Levenshtein distance by recursion on the first characters. -/
def f76lev : List ℕ → List ℕ → ℕ
  | [], ys => ys.length
  | _ :: xs, [] => xs.length + 1
  | x :: xs, y :: ys =>
    min (min (f76lev xs (y :: ys) + 1) (f76lev (x :: xs) ys + 1))
      (f76lev xs ys + if x = y then 0 else 1)

theorem f76lev_cc (x y : ℕ) (xs ys : List ℕ) :
    f76lev (x :: xs) (y :: ys) =
      min (min (f76lev xs (y :: ys) + 1) (f76lev (x :: xs) ys + 1))
        (f76lev xs ys + if x = y then 0 else 1) := by
  rw [f76lev]

theorem f76lev_nil_right (xs : List ℕ) : f76lev xs [] = xs.length := by
  cases xs <;> simp [f76lev]

theorem f76lev_del (x : ℕ) (xs ys : List ℕ) : f76lev (x :: xs) ys ≤ f76lev xs ys + 1 := by
  cases ys with
  | nil => simp [f76lev_nil_right]
  | cons y ys => rw [f76lev_cc]; omega

theorem f76lev_ins (y : ℕ) (xs ys : List ℕ) : f76lev xs (y :: ys) ≤ f76lev xs ys + 1 := by
  cases xs with
  | nil => simp [f76lev]
  | cons x xs => rw [f76lev_cc]; omega

theorem f76lev_le_ins (y : ℕ) : ∀ xs ys : List ℕ, f76lev xs ys ≤ f76lev xs (y :: ys) + 1
  | [], ys => by simp [f76lev]; omega
  | x :: xs, ys => by
    rw [f76lev_cc]
    have h1 := f76lev_le_ins y xs ys
    have h2 := f76lev_del x xs ys
    omega

theorem f76lev_le_del (x : ℕ) : ∀ xs ys : List ℕ, f76lev xs ys ≤ f76lev (x :: xs) ys + 1
  | xs, [] => by simp [f76lev_nil_right]; omega
  | xs, y :: ys => by
    rw [f76lev_cc]
    have h1 := f76lev_le_del x xs ys
    have h2 := f76lev_ins y xs ys
    omega

theorem f76lev_cons_cons (c : ℕ) (xs ys : List ℕ) : f76lev (c :: xs) (c :: ys) = f76lev xs ys := by
  rw [f76lev_cc]
  have h1 := f76lev_le_ins c xs ys
  have h2 := f76lev_le_del c xs ys
  simp only [if_true, add_zero]
  omega

theorem f76lev_single_left (c : ℕ) : ∀ ys : List ℕ, f76lev [c] (ys ++ [c]) = ys.length
  | [] => by simp [f76lev]
  | y :: ys => by
    have ih := f76lev_single_left c ys
    simp only [List.cons_append, List.length_cons]
    rw [f76lev_cc, ih]
    simp only [f76lev, List.length_append, List.length_cons, List.length_nil]
    split_ifs <;> omega

theorem f76lev_single_right (c : ℕ) : ∀ xs : List ℕ, f76lev (xs ++ [c]) [c] = xs.length
  | [] => by simp [f76lev]
  | x :: xs => by
    have ih := f76lev_single_right c xs
    simp only [List.cons_append, List.length_cons]
    rw [f76lev_cc, ih]
    simp only [f76lev_nil_right, List.length_append, List.length_cons, List.length_nil]
    split_ifs <;> omega

theorem f76lev_snoc (c : ℕ) : ∀ xs ys : List ℕ, f76lev (xs ++ [c]) (ys ++ [c]) = f76lev xs ys
  | [], ys => by simpa [f76lev] using f76lev_single_left c ys
  | x :: xs, [] => by simpa [f76lev_nil_right] using f76lev_single_right c (x :: xs)
  | x :: xs, y :: ys => by
    simp only [List.cons_append]
    rw [f76lev_cc, f76lev_cc]
    have h1 := f76lev_snoc c xs (y :: ys)
    have h2 := f76lev_snoc c (x :: xs) ys
    have h3 := f76lev_snoc c xs ys
    simp only [List.cons_append] at h1 h2
    rw [h1, h2, h3]

/-- The string `X[a..a+n)`. -/
def f76sp (X : ℤ → ℕ) (a : ℤ) (n : ℕ) : List ℕ := (List.range n).map (fun i : ℕ => X (a + (i : ℤ)))

theorem f76sp_succ (X : ℤ → ℕ) (a : ℤ) (n : ℕ) :
    f76sp X a (n + 1) = X a :: f76sp X (a + 1) n := by
  simp only [f76sp, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    congr 1; push_cast; ring

theorem f76sp_zero (X : ℤ → ℕ) (a : ℤ) : f76sp X a 0 = [] := by simp [f76sp]

theorem f76cost_cons (X Y : ℤ → ℕ) (u v : ℤ × ℤ) (t : List (ℤ × ℤ)) :
    alnCost X Y (u :: v :: t) = stepCost X Y u v + alnCost X Y (v :: t) := by
  simp [alnCost, edges]

theorem f76mono : ∀ (t : List (ℤ × ℤ)) (u w : ℤ × ℤ), List.IsChain IsStep (u :: t) →
    (u :: t).getLast? = some w → u.1 ≤ w.1 ∧ u.2 ≤ w.2
  | [], u, w, _, h => by simp at h; subst h; simp
  | v :: t, u, w, hc, h => by
    rw [List.isChain_cons_cons] at hc
    have ih := f76mono t v w hc.2 (by simpa [List.getLast?_cons_cons] using h)
    rcases hc.1 with h1 | h1 | h1 <;> subst h1 <;> simp at ih <;> constructor <;> linarith

theorem f76stepCost_del (X Y : ℤ → ℕ) (x y : ℤ) : stepCost X Y (x, y) (x + 1, y) = 1 := by
  simp [stepCost]

theorem f76stepCost_ins (X Y : ℤ → ℕ) (x y : ℤ) : stepCost X Y (x, y) (x, y + 1) = 1 := by
  simp [stepCost]

theorem f76stepCost_diag (X Y : ℤ → ℕ) (x y : ℤ) :
    stepCost X Y (x, y) (x + 1, y + 1) = if X x = Y y then 0 else 1 := by
  simp [stepCost]

theorem f76lower (X Y : ℤ → ℕ) : ∀ (t : List (ℤ × ℤ)) (x y : ℤ) (n m : ℕ),
    List.IsChain IsStep ((x, y) :: t) → ((x, y) :: t).getLast? = some (x + n, y + m) →
    f76lev (f76sp X x n) (f76sp Y y m) ≤ alnCost X Y ((x, y) :: t)
  | [], x, y, n, m, _, h => by
    simp at h
    obtain ⟨hn, hm⟩ := h
    have hn' : n = 0 := by omega
    have hm' : m = 0 := by omega
    subst hn' hm'
    simp [f76sp_zero, f76lev]
  | v :: t, x, y, n, m, hc, h => by
    have hlast : (v :: t).getLast? = some (x + n, y + m) := by
      simpa [List.getLast?_cons_cons] using h
    rw [List.isChain_cons_cons] at hc
    obtain ⟨hs, hc'⟩ := hc
    have hmono := f76mono t v _ hc' hlast
    rw [f76cost_cons]
    rcases hs with h1 | h1 | h1 <;> subst h1 <;> dsimp only at hmono hc' hlast ⊢
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have ih := f76lower X Y t (x + 1) y n' m hc'
        (by rw [hlast]; congr 2; push_cast; ring)
      rw [f76stepCost_del, f76sp_succ]
      have := f76lev_del (X x) (f76sp X (x + 1) n') (f76sp Y y m)
      omega
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have ih := f76lower X Y t x (y + 1) n m' hc'
        (by rw [hlast]; congr 2; push_cast; ring)
      rw [f76stepCost_ins, f76sp_succ]
      have := f76lev_ins (Y y) (f76sp X x n) (f76sp Y (y + 1) m')
      omega
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have ih := f76lower X Y t (x + 1) (y + 1) n' m' hc'
        (by rw [hlast]; congr 2 <;> push_cast <;> ring)
      rw [f76stepCost_diag, f76sp_succ, f76sp_succ, f76lev_cc]
      omega

theorem f76prepend (X Y : ℤ → ℕ) (u v w : ℤ × ℤ) (A : List (ℤ × ℤ)) (hs : IsStep u v)
    (hA : IsAlignment v.1 w.1 v.2 w.2 A) :
    IsAlignment u.1 w.1 u.2 w.2 (u :: A) ∧
      alnCost X Y (u :: A) = stepCost X Y u v + alnCost X Y A := by
  obtain ⟨hh, hl, hc⟩ := hA
  cases A with
  | nil => simp at hh
  | cons a t =>
    simp at hh
    have ha : a = v := by ext <;> simp [hh]
    subst ha
    refine ⟨⟨by simp, ?_, ?_⟩, f76cost_cons X Y u a t⟩
    · rw [List.getLast?_cons_cons]; exact hl
    · rw [List.isChain_cons_cons]; exact ⟨hs, hc⟩

theorem f76upper (X Y : ℤ → ℕ) : ∀ (n m : ℕ) (x y : ℤ), ∃ A : List (ℤ × ℤ),
    IsAlignment x (x + n) y (y + m) A ∧ alnCost X Y A = f76lev (f76sp X x n) (f76sp Y y m)
  | 0, 0, x, y => ⟨[(x, y)], by simp [IsAlignment], by simp [alnCost, edges, f76sp_zero, f76lev]⟩
  | n + 1, 0, x, y => by
    obtain ⟨A, hA, hc⟩ := f76upper X Y n 0 (x + 1) y
    obtain ⟨hA', hc'⟩ := f76prepend X Y (x, y) (x + 1, y) (x + 1 + n, y + (0 : ℕ)) A
      (Or.inl rfl) hA
    refine ⟨(x, y) :: A, ?_, ?_⟩
    · have e : x + 1 + n = x + ↑(n + 1) := by push_cast; ring
      rw [e] at hA'; exact hA'
    · rw [hc', hc, f76stepCost_del, f76sp_succ, f76sp_zero]
      simp [f76lev_nil_right, f76sp]; omega
  | 0, m + 1, x, y => by
    obtain ⟨A, hA, hc⟩ := f76upper X Y 0 m x (y + 1)
    obtain ⟨hA', hc'⟩ := f76prepend X Y (x, y) (x, y + 1) (x + (0 : ℕ), y + 1 + m) A
      (Or.inr (Or.inl rfl)) hA
    refine ⟨(x, y) :: A, ?_, ?_⟩
    · have e : y + 1 + m = y + ↑(m + 1) := by push_cast; ring
      rw [e] at hA'; exact hA'
    · rw [hc', hc, f76stepCost_ins, f76sp_succ, f76sp_zero]
      simp [f76lev, f76sp]; omega
  | n + 1, m + 1, x, y => by
    have ex : x + 1 + n = x + ↑(n + 1) := by push_cast; ring
    have ey : y + 1 + m = y + ↑(m + 1) := by push_cast; ring
    rw [f76sp_succ, f76sp_succ, f76lev_cc, ← f76sp_succ, ← f76sp_succ]
    rcases min_choice (min (f76lev (f76sp X (x + 1) n) (f76sp Y y (m + 1)) + 1)
        (f76lev (f76sp X x (n + 1)) (f76sp Y (y + 1) m) + 1))
        (f76lev (f76sp X (x + 1) n) (f76sp Y (y + 1) m) + if X x = Y y then 0 else 1)
      with h | h <;> rw [h]
    · rcases min_choice (f76lev (f76sp X (x + 1) n) (f76sp Y y (m + 1)) + 1)
          (f76lev (f76sp X x (n + 1)) (f76sp Y (y + 1) m) + 1) with h' | h' <;> rw [h']
      · obtain ⟨A, hA, hc⟩ := f76upper X Y n (m + 1) (x + 1) y
        obtain ⟨hA', hc'⟩ := f76prepend X Y (x, y) (x + 1, y) (x + 1 + n, y + ↑(m + 1)) A
          (Or.inl rfl) hA
        refine ⟨(x, y) :: A, ?_, ?_⟩
        · rw [ex] at hA'; exact hA'
        · rw [hc', hc, f76stepCost_del]; omega
      · obtain ⟨A, hA, hc⟩ := f76upper X Y (n + 1) m x (y + 1)
        obtain ⟨hA', hc'⟩ := f76prepend X Y (x, y) (x, y + 1) (x + ↑(n + 1), y + 1 + m) A
          (Or.inr (Or.inl rfl)) hA
        refine ⟨(x, y) :: A, ?_, ?_⟩
        · rw [ey] at hA'; exact hA'
        · rw [hc', hc, f76stepCost_ins]; omega
    · obtain ⟨A, hA, hc⟩ := f76upper X Y n m (x + 1) (y + 1)
      obtain ⟨hA', hc'⟩ := f76prepend X Y (x, y) (x + 1, y + 1) (x + 1 + n, y + 1 + m) A
        (Or.inr (Or.inr rfl)) hA
      refine ⟨(x, y) :: A, ?_, ?_⟩
      · rw [ex, ey] at hA'; exact hA'
      · rw [hc', hc, f76stepCost_diag]; omega

theorem f76sp_chars (U : List ℕ) : f76sp (chars U) 0 U.length = U := by
  apply List.ext_getElem
  · simp [f76sp]
  · intro i h1 h2
    simp [f76sp, chars, List.getElem?_eq_getElem h2]

theorem f76ed_eq (U V : List ℕ) : ed U V = f76lev U V := by
  obtain ⟨A, hA, hc⟩ := f76upper (chars U) (chars V) U.length V.length 0 0
  rw [f76sp_chars, f76sp_chars] at hc
  simp only [zero_add] at hA
  apply le_antisymm
  · exact Nat.sInf_le ⟨A, hA, hc⟩
  · refine le_csInf ⟨alnCost (chars U) (chars V) A, A, hA, rfl⟩ ?_
    rintro c ⟨B, ⟨hh, hl, hch⟩, rfl⟩
    cases B with
    | nil => simp at hh
    | cons b t =>
      simp at hh
      subst hh
      have := f76lower (chars U) (chars V) t 0 0 U.length V.length hch (by simpa using hl)
      rwa [f76sp_chars, f76sp_chars] at this

theorem solution (A B : List ℕ) (c : ℕ) :
    PMEdits.Main.ed (A ++ [c]) (B ++ [c]) = PMEdits.Main.ed A B ∧
      PMEdits.Main.ed A B = PMEdits.Main.ed (c :: A) (c :: B) := by
  simp only [f76ed_eq, f76lev_snoc, f76lev_cons_cons]
  simp
