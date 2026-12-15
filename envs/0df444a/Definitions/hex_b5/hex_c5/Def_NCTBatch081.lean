-- Prove2me | Definitions.hex_b5.hex_c5.Def_NCTBatch081
-- name    : NCTBatch081
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:21:46.67149+00:00
-- url     : https://prove2.me/theorems/b5c51cb0-776c-5aa7-823f-f9f5743e9a94
-- title:
--   Programs for a repeated sampler
-- statement:
--   A block loop produces the independent question pairs in the repeated verifier. The primitive routines implement the sampler on finite program data and give its cost as a function of the repetition count.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Repeat/Sampler.lean
--   Companion modules in the same revision include MIPRE.Foundations.Repeat.Prims, MIPRE.Foundations.Repeat.MapLoop.

import Definitions.hex_d5.hex_51.Def_NCTSof14
import Definitions.hex_ee.hex_fe.Def_NCTSof04
import Definitions.hex_3d.hex_6e.Def_NCTSof09
import Definitions.hex_13.hex_38.Def_NCTSof03

/- MIPRE.Foundations.Repeat.Prims -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Primitives of the repeated sampler and decider

Three loops of the ambient model that the programs of `thm:parallel-repetition` share
(`planning/repetition-verifier.md`, R3(a)–(b)):

* `powBody`: on the state `(e, bl, bn, acc)` — `e` a unary counter, `bl` and `bn` the bit
  lists of `λ` and `n`, `acc` a list — prepend `|bl| + |bn|` copies of `nil` to `acc`, `e`
  times (`powLoop_runs`). With `acc = []` the result is the unary numeral
  `e · (|λ| + |n|)`; with `acc` the numeral `1` it is the binary numeral `2^{e(|λ| + |n|)}`,
  the repetition count `k(n)` and the parse length `B(n)` of `MIPRE.Repetition`; with `acc`
  the bits of `s ≠ 0` it is `2^{e(|λ| + |n|)} · s`, the dimension of the repeated sampler.
* `dblBody`: on `(m, acc)`, `m` a unary counter and `acc` a unary numeral, double `acc` `m`
  times (`dblLoop_runs`): the unary numeral `2^m` from the unary numeral `m`.
* `takeBody` and `chunkBody`: cut a list into pieces of `s` elements (`Data.chunks`), `s`
  given in unary (`chunkLoop_runs`): the blocks of a vector of `𝔽₂^{k s}`.
-/

namespace MIPRE.Cost

open Data

namespace Data

/-- The elements of a datum read as a list: every datum is a `cons`-chain ending in `nil`. -/
def toList : Data → List Data
  | nil => []
  | cons a b => a :: toList b

@[simp] theorem list_toList : ∀ d : Data, list (toList d) = d
  | nil => rfl
  | cons a b => by simp [toList, list_toList b]

@[simp] theorem toList_list : ∀ l : List Data, toList (list l) = l
  | [] => rfl
  | a :: l => by simp [toList, toList_list l]

theorem size_list_append (l₁ l₂ : List Data) :
    (list (l₁ ++ l₂)).size + 1 = (list l₁).size + (list l₂).size := by
  induction l₁ with
  | nil => simp only [List.nil_append, list_nil, size_nil]; omega
  | cons a l ih => simp only [List.cons_append, size_list_cons] at ih ⊢; omega

theorem size_list_reverse (l : List Data) : (list l.reverse).size = (list l).size := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have := size_list_append l.reverse [a]
    simp only [List.reverse_cons, size_list_cons, list_nil, size_nil] at this ⊢
    omega

theorem size_list_take_le (s : ℕ) (l : List Data) : (list (l.take s)).size ≤ (list l).size := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    cases s with
    | zero => simp only [List.take_zero, list_nil, size_nil, size_list_cons]; omega
    | succ s => simp only [List.take_succ_cons, size_list_cons]; have := ih s; omega

theorem size_list_drop_le (s : ℕ) (l : List Data) : (list (l.drop s)).size ≤ (list l).size := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    cases s with
    | zero => exact le_rfl
    | succ s => simp only [List.drop_succ_cons, size_list_cons]; have := ih s; omega

theorem length_le_size_list' (l : List Data) : l.length + 1 ≤ (list l).size := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.length_cons, size_list_cons]; have := size_pos a; omega

/-- The `i`-th piece of `s` elements of a list. -/
def chunk {α : Type*} (s i : ℕ) (l : List α) : List α := (l.drop (i * s)).take s

/-- The pieces of `s` elements of two lists, in lockstep: as many as the first list has, the
second one's possibly shorter or empty. -/
def chunkPairs (s : ℕ) (hs : 0 < s) : List Data → List Data → List (List Data × List Data)
  | [], _ => []
  | h :: l, y => ((h :: l).take s, y.take s) :: chunkPairs s hs ((h :: l).drop s) (y.drop s)
termination_by l => l.length
decreasing_by simp; omega

theorem chunkPairs_nil (s : ℕ) (hs : 0 < s) (y : List Data) : chunkPairs s hs [] y = [] := by
  rw [chunkPairs]

theorem chunkPairs_cons (s : ℕ) (hs : 0 < s) (h : Data) (l y : List Data) :
    chunkPairs s hs (h :: l) y =
      ((h :: l).take s, y.take s) :: chunkPairs s hs ((h :: l).drop s) (y.drop s) := by
  rw [chunkPairs]

theorem chunkPairs_of_ne_nil (s : ℕ) (hs : 0 < s) {l : List Data} (hl : l ≠ []) (y : List Data) :
    chunkPairs s hs l y = (l.take s, y.take s) :: chunkPairs s hs (l.drop s) (y.drop s) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons h l => exact chunkPairs_cons s hs h l y

/-- With the first list of length `k · s`, the pairs are the `k` pairs of pieces. -/
theorem chunkPairs_eq_ofFn (s : ℕ) (hs : 0 < s) : ∀ (k : ℕ) (l y : List Data),
    l.length = k * s → chunkPairs s hs l y = List.ofFn fun i : Fin k => (chunk s i l, chunk s i y)
  | 0, l, y, hl => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst this
    simp [chunkPairs_nil]
  | k + 1, l, y, hl => by
    have hne : l ≠ [] := by
      intro h; subst h; simp at hl; nlinarith
    rw [chunkPairs_of_ne_nil s hs hne, List.ofFn_succ]
    have hlen : (l.drop s).length = k * s := by
      rw [List.length_drop, hl]; rw [Nat.succ_mul]; omega
    rw [chunkPairs_eq_ofFn s hs k (l.drop s) (y.drop s) hlen]
    congr 1
    · simp [chunk]
    · congr 1
      funext i
      simp only [chunk, Fin.val_succ, List.drop_drop]
      congr 3 <;> ring

/-- Every piece is a piece of the list it came from: the sizes are bounded. -/
theorem size_le_of_mem_chunkPairs (s : ℕ) (hs : 0 < s) (l y : List Data) :
    ∀ p ∈ chunkPairs s hs l y, (list p.1).size ≤ (list l).size ∧ (list p.2).size ≤ (list y).size := by
  induction l, y using chunkPairs.induct s hs with
  | case1 y => simp [chunkPairs_nil]
  | case2 h l y ih =>
    intro p hp
    rw [chunkPairs_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨size_list_take_le _ _, size_list_take_le _ _⟩
    · obtain ⟨h1, h2⟩ := ih p hp
      exact ⟨h1.trans (size_list_drop_le _ _), h2.trans (size_list_drop_le _ _)⟩

/-- The binary digits of `2^m · s`, for `s ≠ 0`: `m` zeros then those of `s`. -/
theorem _root_.Nat.bits_two_pow_mul (m : ℕ) {s : ℕ} (hs : s ≠ 0) :
    (2 ^ m * s).bits = List.replicate m false ++ s.bits := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hne : 2 ^ m * s ≠ 0 := by positivity
    rw [pow_succ, mul_comm (2 ^ m) 2, mul_assoc, Nat.bit0_bits _ hne, ih, List.replicate_succ,
      List.cons_append]

end Data

namespace Prog

/-! ## Prepending `e · (|bl| + |bn|)` copies of `nil` -/

/-- Body of the power walk: on the state `cons u (cons bl (cons bn acc))`, stop with `acc` if
the counter `u` is empty, and otherwise walk `bn` then `bl`, prepending a `nil` to `acc` per
element, and decrement `u`. -/
def powBody : Prog :=
  .elim 0 .nil
    (.elim 0
      (.elim 1 .nil (.elim 1 .nil (.cons .nil (.var 1))))
      (.elim 3 .nil (.elim 1 .nil
        (.let_ (.let_ (.cons (.var 0) (.var 1)) (.loop lenBody))
          (.let_ (.let_ (.cons (.var 3) (.var 0)) (.loop lenBody))
            (.cons (.cons .nil .nil)
              (.cons (.var 7) (.cons (.var 4) (.cons (.var 2) (.var 0))))))))))

theorem powBody_wellScoped : powBody.WellScoped 1 := by
  simp [powBody, WellScoped, lenBody]

/-- The state of the power walk. -/
def powState (e : ℕ) (bl bn acc : List Data) : Data :=
  .cons (ofNat e) (.cons (.list bl) (.cons (.list bn) (.list acc)))

theorem powBody_stop (bl bn acc : List Data) :
    ∃ t ≤ (Data.list acc).size + 8,
      Eval [powState 0 bl bn acc] powBody (.cons .nil (.list acc)) t := by
  have run : Eval [powState 0 bl bn acc] powBody (.cons .nil (.list acc)) _ :=
    Eval.elim_cons (env := [powState 0 bl bn acc]) (i := 0) (n := .nil)
      (a := ofNat 0) (b := .cons (.list bl) (.cons (.list bn) (.list acc))) (by simp [powState])
      (Eval.elim_nil (i := 0) (by simp [ofNat])
        (Eval.elim_cons (i := 1) (n := .nil) (a := .list bl) (b := .cons (.list bn) (.list acc))
          (by simp)
          (Eval.elim_cons (i := 1) (n := .nil) (a := .list bn) (b := .list acc) (by simp)
            (Eval.cons (Eval.nil _) (Eval.var_of_get (i := 1) (v := .list acc) (by simp))))))
  exact ⟨_, by omega, run⟩

/-- The size of a list of `m` copies of `nil` in front of `acc`. -/
theorem size_list_replicate_nil_append (m : ℕ) (acc : List Data) :
    (Data.list (List.replicate m .nil ++ acc)).size = 2 * m + (Data.list acc).size := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ, List.cons_append, Data.size_list_cons, ih]; simp; omega

/-- One iteration of the power walk. -/
theorem powBody_step (e : ℕ) (bl bn acc : List Data) :
    ∃ t ≤ (bn.length + 1) * ((Data.list bl).size + (Data.list bn).size + (Data.list acc).size +
        2 * bn.length + 13) +
      (bl.length + 1) * ((Data.list bl).size + (Data.list bn).size + (Data.list acc).size +
        2 * bn.length + 2 * bl.length + 13) +
      4 * ((Data.list bl).size + (Data.list bn).size + (Data.list acc).size + 2 * e + 2 * bn.length +
        2 * bl.length) + 40,
      Eval [powState (e + 1) bl bn acc] powBody
        (.cons (.cons .nil .nil)
          (powState e bl bn (List.replicate (bl.length + bn.length) .nil ++ acc))) t := by
  set r' : Data := .cons (.list bn) (.list acc) with hr'
  set r : Data := .cons (.list bl) r' with hr
  set st : Data := powState (e + 1) bl bn acc with hst
  have hS₁ : (Data.list bn).size + (Data.list acc).size + 2 * bn.length ≤
      (Data.list bl).size + (Data.list bn).size + (Data.list acc).size + 2 * bn.length := by omega
  obtain ⟨t₁, ht₁, h₁⟩ := lenLoop_runs bn acc
    [.list bn, .list acc, .list bl, r', .nil, ofNat e, ofNat (e + 1), r, st] _ hS₁
  set acc₁ : List Data := List.replicate bn.length .nil ++ acc with hacc₁
  have hsz₁ : (Data.list acc₁).size = 2 * bn.length + (Data.list acc).size :=
    size_list_replicate_nil_append _ _
  have hS₂ : (Data.list bl).size + (Data.list acc₁).size + 2 * bl.length ≤
      (Data.list bl).size + (Data.list bn).size + (Data.list acc).size + 2 * bn.length +
        2 * bl.length := by rw [hsz₁]; omega
  obtain ⟨t₂, ht₂, h₂⟩ := lenLoop_runs bl acc₁
    [.list acc₁, .list bn, .list acc, .list bl, r', .nil, ofNat e, ofNat (e + 1), r, st] _ hS₂
  have hfin : List.replicate bl.length .nil ++ acc₁ =
      List.replicate (bl.length + bn.length) .nil ++ acc := by
    rw [hacc₁, ← List.append_assoc, ← List.replicate_add]
  rw [hfin] at h₂
  set acc₂ : List Data := List.replicate (bl.length + bn.length) .nil ++ acc with hacc₂
  have hsz₂ : (Data.list acc₂).size = 2 * (bl.length + bn.length) + (Data.list acc).size :=
    size_list_replicate_nil_append _ _
  have run : Eval [st] powBody (.cons (.cons .nil .nil) (powState e bl bn acc₂)) _ :=
    Eval.elim_cons (env := [st]) (i := 0) (n := .nil) (a := ofNat (e + 1)) (b := r)
      (by simp [hst, powState, hr, hr'])
      (Eval.elim_cons (i := 0) (a := .nil) (b := ofNat e) (by simp [ofNat])
        (Eval.elim_cons (i := 3) (n := .nil) (a := .list bl) (b := r') (by simp [hr])
          (Eval.elim_cons (i := 1) (n := .nil) (a := .list bn) (b := .list acc) (by simp [hr'])
            (Eval.let_
              (Eval.let_ (Eval.cons (Eval.var_of_get (i := 0) (v := .list bn) (by simp))
                (Eval.var_of_get (i := 1) (v := .list acc) (by simp))) h₁)
              (Eval.let_
                (Eval.let_ (Eval.cons (Eval.var_of_get (i := 3) (v := .list bl) (by simp))
                  (Eval.var_of_get (i := 0) (v := .list acc₁) (by simp))) h₂)
                (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _))
                  (Eval.cons (Eval.var_of_get (i := 7) (v := ofNat e) (by simp))
                    (Eval.cons (Eval.var_of_get (i := 4) (v := .list bl) (by simp))
                      (Eval.cons (Eval.var_of_get (i := 2) (v := .list bn) (by simp))
                        (Eval.var_of_get (i := 0) (v := .list acc₂) (by simp)))))))))))
  refine ⟨_, ?_, run⟩
  simp only [size_ofNat, hsz₁, hsz₂]
  omega

/-- The cost of the power walk with counter `e` on lists of total length `L` and total size
`Σ`: `(e + 1)` rounds, each polynomial in the sizes. -/
def powCost (e L sz : ℕ) : ℕ := (e + 1) * (8 * (L + 1) * (sz + 2 * e * L + e + 14))

/-- The power walk: `e` rounds, each prepending `|bl| + |bn|` copies of `nil`. -/
theorem powLoop_runs (e : ℕ) (bl bn acc : List Data) (env : Env) :
    ∃ t ≤ powCost e (bl.length + bn.length)
        ((Data.list bl).size + (Data.list bn).size + (Data.list acc).size),
      Eval (powState e bl bn acc :: env) (.loop powBody)
        (.list (List.replicate (e * (bl.length + bn.length)) .nil ++ acc)) t := by
  induction e generalizing acc with
  | zero =>
    obtain ⟨t, ht, h⟩ := powBody_stop bl bn acc
    refine ⟨t + 1, ?_, ?_⟩
    · unfold powCost
      nlinarith [Nat.zero_le ((bl.length + bn.length) * (Data.list acc).size),
        Nat.zero_le ((bl.length + bn.length) * ((Data.list bl).size + (Data.list bn).size))]
    · simpa using Eval.loop_stop (Eval.append_of_wellScoped h powBody_wellScoped env)
  | succ e ih =>
    obtain ⟨t₁, ht₁, h₁⟩ := powBody_step e bl bn acc
    obtain ⟨t₂, ht₂, h₂⟩ := ih (List.replicate (bl.length + bn.length) .nil ++ acc)
    have hres : List.replicate (e * (bl.length + bn.length)) .nil ++
        (List.replicate (bl.length + bn.length) .nil ++ acc) =
        List.replicate ((e + 1) * (bl.length + bn.length)) .nil ++ acc := by
      rw [← List.append_assoc, ← List.replicate_add]; congr 2; ring
    rw [hres] at h₂
    refine ⟨t₁ + t₂ + 1, ?_,
      Eval.loop_step (Eval.append_of_wellScoped h₁ powBody_wellScoped env) h₂⟩
    rw [size_list_replicate_nil_append] at ht₂
    set L := bl.length + bn.length with hL
    set sz := (Data.list bl).size + (Data.list bn).size + (Data.list acc).size with hsz
    set D : ℕ := 8 * (L + 1) * (sz + 2 * (e + 1) * L + (e + 1) + 14) with hD
    have hbl : bl.length ≤ L := by omega
    have hbn : bn.length ≤ L := by omega
    -- the step is below one round's budget
    have hstep : t₁ + 1 ≤ D := by
      rw [hD]
      have h1 : (bn.length + 1) * (sz + 2 * bn.length + 13) ≤ (L + 1) * (sz + 2 * L + 13) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h2 : (bl.length + 1) * (sz + 2 * bn.length + 2 * bl.length + 13) ≤
          (L + 1) * (sz + 2 * L + 13) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h3 : 4 * (sz + 2 * e + 2 * bn.length + 2 * bl.length) ≤ 4 * (sz + 2 * e + 2 * L) := by
        omega
      have h4 : (L + 1) * (sz + 2 * L + 13) + (L + 1) * (sz + 2 * L + 13) + 4 * (sz + 2 * e + 2 * L) +
          40 < 8 * (L + 1) * (sz + 2 * (e + 1) * L + (e + 1) + 14) := by
        nlinarith [Nat.zero_le (L * sz), Nat.zero_le (L * L), Nat.zero_le (L * e), Nat.zero_le (e * L * L)]
      omega
    -- the remaining rounds are below their budgets
    have hrest : t₂ ≤ (e + 1) * D := by
      refine ht₂.trans ?_
      unfold powCost
      rw [hD]
      refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
      rw [hsz]
      nlinarith
    unfold powCost
    rw [← hD, Nat.succ_mul]
    omega

/-! ## Doubling a unary numeral -/

/-- Body of the doubling loop: on the state `cons u acc`, stop with `acc` if the counter `u` is
empty, and otherwise replace `acc` by `acc ++ acc` (reversal onto itself, `acc` being a list of
`nil`s) and decrement `u`. -/
def dblBody : Prog :=
  .elim 0 .nil
    (.elim 0 (.cons .nil (.var 1))
      (.let_ (.let_ (.cons (.var 3) (.var 3)) revOntoProg)
        (.cons (.cons .nil .nil) (.cons (.var 2) (.var 0)))))

theorem dblBody_wellScoped : dblBody.WellScoped 1 := by
  simp [dblBody, WellScoped, revOntoProg, revOntoBody]

theorem dblBody_stop (a : ℕ) :
    ∃ t ≤ 2 * a + 8, Eval [Data.cons (ofNat 0) (ofNat a)] dblBody (.cons .nil (ofNat a)) t := by
  have run : Eval [Data.cons (ofNat 0) (ofNat a)] dblBody (.cons .nil (ofNat a)) _ :=
    Eval.elim_cons (env := [Data.cons (ofNat 0) (ofNat a)]) (i := 0) (n := .nil) (a := ofNat 0)
      (b := ofNat a) (by simp)
      (Eval.elim_nil (i := 0) (by simp [ofNat])
        (Eval.cons (Eval.nil _) (Eval.var_of_get (i := 1) (v := ofNat a) (by simp))))
  exact ⟨_, by simp only [size_ofNat]; omega, run⟩

theorem dblBody_step (m a : ℕ) :
    ∃ t ≤ (a + 1) * (4 * a + 14) + 10 * a + 2 * m + 30,
      Eval [Data.cons (ofNat (m + 1)) (ofNat a)] dblBody
        (.cons (.cons .nil .nil) (.cons (ofNat m) (ofNat (2 * a)))) t := by
  have hrev := revOntoProg_runs (List.replicate a .nil) (List.replicate a .nil)
    [.nil, ofNat m, ofNat (m + 1), ofNat a, Data.cons (ofNat (m + 1)) (ofNat a)] (4 * a + 2)
    (by rw [← ofNat_eq_list_replicate, size_ofNat]; omega)
  obtain ⟨t₁, ht₁, h₁⟩ := hrev
  have hres : Data.list ((List.replicate a Data.nil).reverse ++ List.replicate a .nil) = ofNat (2 * a) := by
    rw [List.reverse_replicate, ← List.replicate_add, ← ofNat_eq_list_replicate, Nat.two_mul]
  rw [hres, ← ofNat_eq_list_replicate] at h₁
  have run : Eval [Data.cons (ofNat (m + 1)) (ofNat a)] dblBody
      (.cons (.cons .nil .nil) (.cons (ofNat m) (ofNat (2 * a)))) _ :=
    Eval.elim_cons (env := [Data.cons (ofNat (m + 1)) (ofNat a)]) (i := 0) (n := .nil)
      (a := ofNat (m + 1)) (b := ofNat a) (by simp)
      (Eval.elim_cons (i := 0) (a := .nil) (b := ofNat m) (by simp [ofNat])
        (Eval.let_
          (Eval.let_ (Eval.cons (Eval.var_of_get (i := 3) (v := ofNat a) (by simp))
            (Eval.var_of_get (i := 3) (v := ofNat a) (by simp))) h₁)
          (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _))
            (Eval.cons (Eval.var_of_get (i := 2) (v := ofNat m) (by simp))
              (Eval.var_of_get (i := 0) (v := ofNat (2 * a)) (by simp))))))
  refine ⟨_, ?_, run⟩
  simp only [size_ofNat, List.length_replicate] at ht₁ ⊢
  have : (a + 1) * (4 * a + 2 + 12) = (a + 1) * (4 * a + 14) := by ring
  omega

/-- The cost of the doubling loop: `m` rounds from the numeral `a`, the last on `2^m a`. -/
def dblCost (m a : ℕ) : ℕ := (m + 1) * ((2 ^ m * a + 1) * (4 * 2 ^ m * a + 14) + 10 * 2 ^ m * a + 2 * m + 32)

/-- The doubling loop: `dblBody` on `(m, a)` computes `2^m · a`. -/
theorem dblLoop_runs (m a : ℕ) (env : Env) :
    ∃ t ≤ dblCost m a,
      Eval (Data.cons (ofNat m) (ofNat a) :: env) (.loop dblBody) (ofNat (2 ^ m * a)) t := by
  induction m generalizing a with
  | zero =>
    obtain ⟨t, ht, h⟩ := dblBody_stop a
    refine ⟨t + 1, ?_, ?_⟩
    · unfold dblCost; simp only [pow_zero, one_mul]; nlinarith
    · simpa using Eval.loop_stop (Eval.append_of_wellScoped h dblBody_wellScoped env)
  | succ m ih =>
    obtain ⟨t₁, ht₁, h₁⟩ := dblBody_step m a
    obtain ⟨t₂, ht₂, h₂⟩ := ih (2 * a)
    have hres : 2 ^ m * (2 * a) = 2 ^ (m + 1) * a := by ring
    rw [hres] at h₂
    refine ⟨t₁ + t₂ + 1, ?_,
      Eval.loop_step (Eval.append_of_wellScoped h₁ dblBody_wellScoped env) h₂⟩
    unfold dblCost at ht₂ ⊢
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    rw [hpow]
    have ha : a ≤ 2 ^ m * a := Nat.le_mul_of_pos_left a (pow_pos (by norm_num) m)
    have h1 : (a + 1) * (4 * a + 14) ≤ (2 * 2 ^ m * a + 1) * (4 * (2 * 2 ^ m) * a + 14) :=
      Nat.mul_le_mul (by nlinarith) (by nlinarith)
    have h2 : (2 ^ m * (2 * a) + 1) * (4 * 2 ^ m * (2 * a) + 14) + 10 * 2 ^ m * (2 * a) + 2 * m + 32 ≤
        (2 * 2 ^ m * a + 1) * (4 * (2 * 2 ^ m) * a + 14) + 10 * (2 * 2 ^ m) * a + 2 * (m + 1) + 32 := by
      have e1 : 2 ^ m * (2 * a) = 2 * 2 ^ m * a := by ring
      have e2 : 4 * 2 ^ m * (2 * a) = 4 * (2 * 2 ^ m) * a := by ring
      have e3 : 10 * 2 ^ m * (2 * a) = 10 * (2 * 2 ^ m) * a := by ring
      rw [e1, e2, e3]; omega
    have h3 : t₂ ≤ (m + 1) * ((2 * 2 ^ m * a + 1) * (4 * (2 * 2 ^ m) * a + 14) +
        10 * (2 * 2 ^ m) * a + 2 * (m + 1) + 32) := ht₂.trans (Nat.mul_le_mul_left _ h2)
    rw [Nat.succ_mul]
    nlinarith

/-! ## Taking a prefix of given unary length -/

/-- Body of the take loop: on the state `cons u (cons rem cur)`, stop with `cons rem cur` if the
counter `u` is empty or `rem` is; otherwise move the head of `rem` onto `cur` and decrement. -/
def takeBody : Prog :=
  .elim 0 .nil
    (.elim 0 (.cons .nil (.var 1))
      (.elim 3 .nil
        (.elim 0 (.cons .nil (.cons .nil (.var 1)))
          (.cons (.cons .nil .nil)
            (.cons (.var 5) (.cons (.var 1) (.cons (.var 0) (.var 3))))))))

theorem takeBody_wellScoped : takeBody.WellScoped 1 := by
  simp [takeBody, WellScoped]

/-- The state of the take loop. -/
def takeState (c : ℕ) (rem cur : List Data) : Data :=
  .cons (ofNat c) (.cons (.list rem) (.list cur))

theorem takeBody_stop_counter (rem cur : List Data) :
    ∃ t ≤ (Data.list rem).size + (Data.list cur).size + 8,
      Eval [takeState 0 rem cur] takeBody (.cons .nil (.cons (.list rem) (.list cur))) t := by
  have run : Eval [takeState 0 rem cur] takeBody (.cons .nil (.cons (.list rem) (.list cur))) _ :=
    Eval.elim_cons (env := [takeState 0 rem cur]) (i := 0) (n := .nil) (a := ofNat 0)
      (b := .cons (.list rem) (.list cur)) (by simp [takeState])
      (Eval.elim_nil (i := 0) (by simp [ofNat])
        (Eval.cons (Eval.nil _)
          (Eval.var_of_get (i := 1) (v := .cons (.list rem) (.list cur)) (by simp))))
  exact ⟨_, by simp only [Data.size_cons]; omega, run⟩

theorem takeBody_stop_empty (c : ℕ) (cur : List Data) :
    ∃ t ≤ (Data.list cur).size + 2 * c + 12,
      Eval [takeState (c + 1) [] cur] takeBody (.cons .nil (.cons (.list []) (.list cur))) t := by
  have run : Eval [takeState (c + 1) [] cur] takeBody (.cons .nil (.cons (.list []) (.list cur))) _ :=
    Eval.elim_cons (env := [takeState (c + 1) [] cur]) (i := 0) (n := .nil) (a := ofNat (c + 1))
      (b := .cons (.list []) (.list cur)) (by simp [takeState])
      (Eval.elim_cons (i := 0) (a := .nil) (b := ofNat c) (by simp [ofNat])
        (Eval.elim_cons (i := 3) (n := .nil) (a := .list []) (b := .list cur) (by simp)
          (Eval.elim_nil (i := 0) (by simp)
            (Eval.cons (Eval.nil _) (Eval.cons (Eval.nil _)
              (Eval.var_of_get (i := 1) (v := .list cur) (by simp)))))))
  exact ⟨_, by omega, run⟩

theorem takeBody_step (c : ℕ) (h : Data) (rem cur : List Data) :
    ∃ t ≤ (Data.list rem).size + h.size + (Data.list cur).size + 2 * c + 18,
      Eval [takeState (c + 1) (h :: rem) cur] takeBody
        (.cons (.cons .nil .nil) (takeState c rem (h :: cur))) t := by
  have run : Eval [takeState (c + 1) (h :: rem) cur] takeBody
      (.cons (.cons .nil .nil) (takeState c rem (h :: cur))) _ :=
    Eval.elim_cons (env := [takeState (c + 1) (h :: rem) cur]) (i := 0) (n := .nil)
      (a := ofNat (c + 1)) (b := .cons (.list (h :: rem)) (.list cur)) (by simp [takeState])
      (Eval.elim_cons (i := 0) (a := .nil) (b := ofNat c) (by simp [ofNat])
        (Eval.elim_cons (i := 3) (n := .nil) (a := .list (h :: rem)) (b := .list cur) (by simp)
          (Eval.elim_cons (i := 0) (a := h) (b := .list rem) (by simp)
            (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _))
              (Eval.cons (Eval.var_of_get (i := 5) (v := ofNat c) (by simp))
                (Eval.cons (Eval.var_of_get (i := 1) (v := .list rem) (by simp))
                  (Eval.cons (Eval.var_of_get (i := 0) (v := h) (by simp))
                    (Eval.var_of_get (i := 3) (v := .list cur) (by simp)))))))))
  exact ⟨_, by simp only [size_ofNat]; omega, run⟩

/-- The take loop: `c` elements moved from `rem` onto `cur`, reversed. -/
theorem takeLoop_runs (c : ℕ) (rem cur : List Data) (env : Env) :
    ∃ t ≤ (c + 1) * ((Data.list rem).size + (Data.list cur).size + 2 * c + 20),
      Eval (takeState c rem cur :: env) (.loop takeBody)
        (.cons (.list (rem.drop c)) (.list ((rem.take c).reverse ++ cur))) t := by
  induction c generalizing rem cur with
  | zero =>
    obtain ⟨t, ht, h⟩ := takeBody_stop_counter rem cur
    refine ⟨t + 1, by omega, ?_⟩
    simpa using Eval.loop_stop (Eval.append_of_wellScoped h takeBody_wellScoped env)
  | succ c ih =>
    cases rem with
    | nil =>
      obtain ⟨t, ht, h⟩ := takeBody_stop_empty c cur
      refine ⟨t + 1, ?_, ?_⟩
      · simp only [Data.list_nil, Data.size_nil] at ht ⊢; nlinarith
      · simpa using Eval.loop_stop (Eval.append_of_wellScoped h takeBody_wellScoped env)
    | cons h rem =>
      obtain ⟨t₁, ht₁, h₁⟩ := takeBody_step c h rem cur
      obtain ⟨t₂, ht₂, h₂⟩ := ih rem (h :: cur)
      have hres : (rem.take c).reverse ++ (h :: cur) = ((h :: rem).take (c + 1)).reverse ++ cur := by
        simp [List.take_succ_cons, List.reverse_cons]
      rw [hres] at h₂
      refine ⟨t₁ + t₂ + 1, ?_,
        Eval.loop_step (Eval.append_of_wellScoped h₁ takeBody_wellScoped env) h₂⟩
      simp only [Data.size_list_cons] at ht₁ ht₂ ⊢
      have := Nat.succ_mul (c + 1) ((h.size + (Data.list rem).size + 1) + (Data.list cur).size + 2 * (c + 1) + 20)
      nlinarith

end Prog

end MIPRE.Cost

end

/- MIPRE.Foundations.Repeat.MapLoop -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The block loop of the repeated sampler

The repeated sampler of `thm:parallel-repetition` answers a marginal, linear or factor query
on `𝔽₂^{k s}` by cutting the vectors of the query into `k` blocks of `s` coordinates, asking
the input sampler about each block, and concatenating the answers
(`planning/repetition-verifier.md`, R3(b)). This module is that loop:

* `pairTakeProg` cuts the first `s` elements off two lists at once;
* `mapBody` is the body of the loop, on the state `(s, remU, remY, ctx, acc)`: stop with `acc`
  once `remU` is exhausted, and otherwise cut a block off `remU` and `remY`, build the query
  `(n, kind, w, j, blockU, blockY)` from the context `ctx = (S̄, n, kind, w, j)`, run the input
  sampler `S̄` on it through the universal machine `univ`, and push the answer, reversed, onto
  `acc`;
* `mapLoop_runs` is the loop: its output is the reversed concatenation of the answers on the
  pairs of blocks `Data.chunkPairs`, in time `(|remU| + 1)` times a quadratic in a bound `Z`
  on the sizes in play and the cost `Tu` of one call.

The loop is uniform in the query kind: the blocks of an absent vector are empty, which is the
encoding of the empty bit string, so a marginal or factor query — whose last component is
empty — goes through the same code as a linear one. The answers are a parameter `f` of the
run lemma, known only on the pairs of blocks that occur: on well-formed queries they are the
input sampler's answers, on arbitrary ones whatever it halts with.
-/

namespace MIPRE.Cost

open Data

namespace Prog

/-! ## Cutting a block off two lists -/

/-- On `cons us (cons remU remY)` with `us` the unary numeral `s`: the pair of remainders and
the pair of blocks, `cons remU' (cons remY' (cons blockU blockY))`. -/
def pairTakeProg : Prog :=
  .elim 0 .nil
    (.elim 1 .nil
      (.let_ (.cons (.var 2) (.cons (.var 0) .nil))
        (.let_ (.loop takeBody)
          (.let_ (.cons (.var 4) (.cons (.var 3) .nil))
            (.let_ (.loop takeBody)
              (.elim 2 .nil
                (.elim 2 .nil
                  (.let_ (callVar 3 revProg)
                    (.let_ (callVar 2 revProg)
                      (.cons (.var 4) (.cons (.var 2) (.cons (.var 1) (.var 0)))))))))))))

theorem pairTakeProg_wellScoped : pairTakeProg.WellScoped 1 := by
  simp [pairTakeProg, WellScoped, takeBody, callVar, revProg, revOntoProg, revOntoBody]

/-- The cost of `pairTakeProg` on a numeral `s` and lists of sizes `U`, `Y`. -/
def pairTakeCost (s U Y : ℕ) : ℕ :=
  2 * ((s + 1) * (U + Y + 2 * s + 21)) + 2 * ((U + 2) * (U + Y + 13)) +
    2 * ((Y + 2) * (U + Y + 13)) + 4 * s + 8 * U + 8 * Y + 40

theorem pairTakeProg_runs (s : ℕ) (remU remY : List Data) :
    ∃ t ≤ pairTakeCost s (list remU).size (list remY).size,
      pairTakeProg.Runs (.cons (ofNat s) (.cons (list remU) (list remY)))
        (.cons (list (remU.drop s)) (.cons (list (remY.drop s))
          (.cons (list (remU.take s)) (list (remY.take s))))) t := by
  set inp : Data := .cons (ofNat s) (.cons (list remU) (list remY)) with hinp
  obtain ⟨t₁, ht₁, h₁⟩ := takeLoop_runs s remU [] [list remU, list remY, ofNat s,
    .cons (list remU) (list remY), inp]
  set tu : Data := .cons (list (remU.drop s)) (list ((remU.take s).reverse ++ [])) with htu
  obtain ⟨t₂, ht₂, h₂⟩ := takeLoop_runs s remY [] [tu, takeState s remU [], list remU, list remY,
    ofNat s, .cons (list remU) (list remY), inp]
  set ty : Data := .cons (list (remY.drop s)) (list ((remY.take s).reverse ++ [])) with hty
  obtain ⟨t₃, ht₃, h₃⟩ := revProg_runs ((remU.take s).reverse ++ [])
  obtain ⟨t₄, ht₄, h₄⟩ := revProg_runs ((remY.take s).reverse ++ [])
  have e₃ : ((remU.take s).reverse ++ []).reverse = remU.take s := by simp
  have e₄ : ((remY.take s).reverse ++ []).reverse = remY.take s := by simp
  rw [e₃] at h₃
  rw [e₄] at h₄
  have run : Eval [inp] pairTakeProg (.cons (list (remU.drop s)) (.cons (list (remY.drop s))
      (.cons (list (remU.take s)) (list (remY.take s))))) _ :=
    Eval.elim_cons (env := [inp]) (i := 0) (n := .nil) (a := ofNat s)
      (b := .cons (list remU) (list remY)) (by simp [hinp])
      (Eval.elim_cons (i := 1) (n := .nil) (a := list remU) (b := list remY) (by simp)
        (Eval.let_ (Eval.cons (Eval.var_of_get (i := 2) (v := ofNat s) (by simp))
            (Eval.cons (Eval.var_of_get (i := 0) (v := list remU) (by simp)) (Eval.nil _)))
          (Eval.let_ h₁
            (Eval.let_ (Eval.cons (Eval.var_of_get (i := 4) (v := ofNat s) (by simp))
                (Eval.cons (Eval.var_of_get (i := 3) (v := list remY) (by simp)) (Eval.nil _)))
              (Eval.let_ h₂
                (Eval.elim_cons (i := 2) (n := .nil) (a := list (remU.drop s))
                  (b := list ((remU.take s).reverse ++ [])) (by simp [htu])
                  (Eval.elim_cons (i := 2) (n := .nil) (a := list (remY.drop s))
                    (b := list ((remY.take s).reverse ++ [])) (by simp [hty])
                    (Eval.let_ (callVar_eval revProg_wellScoped (i := 3)
                        (v := list ((remU.take s).reverse ++ [])) (by simp) h₃)
                      (Eval.let_ (callVar_eval revProg_wellScoped (i := 2)
                          (v := list ((remY.take s).reverse ++ [])) (by simp) h₄)
                        (Eval.cons (Eval.var_of_get (i := 4) (v := list (remU.drop s)) (by simp))
                          (Eval.cons (Eval.var_of_get (i := 2) (v := list (remY.drop s)) (by simp))
                            (Eval.cons (Eval.var_of_get (i := 1) (v := list (remU.take s)) (by simp))
                              (Eval.var_of_get (i := 0) (v := list (remY.take s)) (by simp))))))))))))))
  refine ⟨_, ?_, run⟩
  simp only [size_ofNat, List.append_nil, size_list_reverse, list_nil, size_nil,
    List.length_reverse] at ht₁ ht₂ ht₃ ht₄ ⊢
  have hU : (list (remU.take s)).size ≤ (list remU).size := size_list_take_le s remU
  have hY : (list (remY.take s)).size ≤ (list remY).size := size_list_take_le s remY
  have hU' : (list (remU.drop s)).size ≤ (list remU).size := size_list_drop_le s remU
  have hY' : (list (remY.drop s)).size ≤ (list remY).size := size_list_drop_le s remY
  have hlU : (remU.take s).length + 1 ≤ (list (remU.take s)).size := length_le_size_list' _
  have hlY : (remY.take s).length + 1 ≤ (list (remY.take s)).size := length_le_size_list' _
  have h₃' : ((remU.take s).length + 1 + 1) * ((list (remU.take s)).size + 1 + 12) ≤
      ((list remU).size + 2) * ((list remU).size + 13) := Nat.mul_le_mul (by omega) (by omega)
  have h₄' : ((remY.take s).length + 1 + 1) * ((list (remY.take s)).size + 1 + 12) ≤
      ((list remY).size + 2) * ((list remY).size + 13) := Nat.mul_le_mul (by omega) (by omega)
  have h₁' : (s + 1) * ((list remU).size + 1 + 2 * s + 20) ≤
      (s + 1) * ((list remU).size + (list remY).size + 2 * s + 21) :=
    Nat.mul_le_mul_left _ (by omega)
  have h₂' : (s + 1) * ((list remY).size + 1 + 2 * s + 20) ≤
      (s + 1) * ((list remU).size + (list remY).size + 2 * s + 21) :=
    Nat.mul_le_mul_left _ (by omega)
  have h₃'' : ((list remU).size + 2) * ((list remU).size + 13) ≤
      ((list remU).size + 2) * ((list remU).size + (list remY).size + 13) :=
    Nat.mul_le_mul_left _ (by omega)
  have h₄'' : ((list remY).size + 2) * ((list remY).size + 13) ≤
      ((list remY).size + 2) * ((list remU).size + (list remY).size + 13) :=
    Nat.mul_le_mul_left _ (by omega)
  unfold pairTakeCost
  omega

/-! ## The loop body -/

/-- The context of the loop: the input sampler `S̄` and the fixed part `(n, kind, w, j)` of the
query. -/
def mapCtx (sD nD kD wD jD : Data) : Data := .cons sD (.cons nD (.cons kD (.cons wD jD)))

/-- The input of the universal machine for one block: `(S̄, (n, kind, w, j, blockU, blockY))`. -/
def mapQuery (sD nD kD wD jD cU cY : Data) : Data :=
  .cons sD (.cons nD (.cons kD (.cons wD (.cons jD (.cons cU cY)))))

/-- The state of the loop. -/
def mapState (s : ℕ) (remU remY : List Data) (ctx : Data) (acc : List Data) : Data :=
  .cons (ofNat s) (.cons (list remU) (.cons (list remY) (.cons ctx (list acc))))

/-- The body of the block loop, with `univ` the universal machine. -/
def mapBody (univ : Prog) : Prog :=
  .elim 0 .nil
    (.elim 1 .nil
      (.elim 1 .nil
        (.elim 1 .nil
          (.elim 4 (.cons .nil (.var 1))
            (.let_ (.cons (.var 8) (.cons (.var 6) (.var 4)))
              (.let_ (callVar 0 pairTakeProg)
                (.elim 0 .nil
                  (.elim 1 .nil
                    (.elim 1 .nil
                      (.elim 10 .nil
                        (.elim 1 .nil
                          (.elim 1 .nil
                            (.elim 1 .nil
                              (.let_ (.cons (.var 6) (.cons (.var 4) (.cons (.var 2)
                                  (.cons (.var 0) (.cons (.var 1) (.cons (.var 8) (.var 9)))))))
                                (.let_ (callVar 0 univ)
                                  (.let_ (.cons (.var 0) (.var 21))
                                    (.let_ (callVar 0 revOntoProg)
                                      (.cons (.cons .nil .nil)
                                        (.cons (.var 28) (.cons (.var 16) (.cons (.var 14)
                                          (.cons (.var 22) (.var 0)))))))))))))))))))))))

theorem mapBody_wellScoped {univ : Prog} (hU : univ.WellScoped 1) : (mapBody univ).WellScoped 1 := by
  simp only [mapBody, WellScoped, callVar]
  refine ⟨by omega, trivial, by omega, trivial, by omega, trivial, by omega, trivial, by omega,
    ⟨trivial, by omega⟩, ⟨⟨by omega, by omega, by omega⟩, ⟨⟨by omega,
      pairTakeProg_wellScoped.mono (by omega) _⟩, by omega, trivial, by omega, trivial, by omega,
      trivial, by omega, trivial, by omega, trivial, by omega, trivial, by omega, trivial,
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
      ⟨⟨by omega, hU.mono (by omega) _⟩, ⟨by omega, by omega⟩, ⟨⟨by omega,
        revOntoProg_wellScoped.mono (by omega) _⟩, ⟨trivial, trivial⟩, by omega, by omega,
        by omega, by omega, by omega⟩⟩⟩⟩⟩

theorem mapBody_stop (univ : Prog) (s : ℕ) (remY : List Data) (ctx : Data) (acc : List Data) :
    ∃ t ≤ (list acc).size + 8,
      Eval [mapState s [] remY ctx acc] (mapBody univ) (.cons .nil (list acc)) t := by
  have run : Eval [mapState s [] remY ctx acc] (mapBody univ) (.cons .nil (list acc)) _ :=
    Eval.elim_cons (env := [mapState s [] remY ctx acc]) (i := 0) (n := .nil) (a := ofNat s)
      (b := .cons (list []) (.cons (list remY) (.cons ctx (list acc)))) (by simp [mapState])
      (Eval.elim_cons (i := 1) (n := .nil) (a := list []) (b := .cons (list remY) (.cons ctx (list acc)))
        (by simp)
        (Eval.elim_cons (i := 1) (n := .nil) (a := list remY) (b := .cons ctx (list acc)) (by simp)
          (Eval.elim_cons (i := 1) (n := .nil) (a := ctx) (b := list acc) (by simp)
            (Eval.elim_nil (i := 4) (by simp)
              (Eval.cons (Eval.nil _) (Eval.var_of_get (i := 1) (v := list acc) (by simp)))))))
  exact ⟨_, by omega, run⟩

/-- The cost of one iteration, in the numeral `s`, the sizes `U, Y` of the remainders, `C` of
the context, `A` of the accumulator, and the cost `Tu` of the call. -/
def mapStepCost (s U Y C A Tu : ℕ) : ℕ :=
  pairTakeCost s U Y + (Tu + 1) * (Tu + A + 12) + 6 * s + 6 * U + 6 * Y + 3 * C + 3 * A +
    4 * Tu + 70

/-- One iteration: the block is cut, the call made, its answer pushed reversed onto `acc`. -/
theorem mapBody_step {univ : Prog} (hU : univ.WellScoped 1) (s : ℕ) (h : Data)
    (l remY : List Data) (sD nD kD wD jD : Data) (acc : List Data) {r : Data} {tu : ℕ}
    (hr : Eval [mapQuery sD nD kD wD jD (list ((h :: l).take s)) (list (remY.take s))] univ r tu) :
    ∃ t ≤ mapStepCost s (list (h :: l)).size (list remY).size (mapCtx sD nD kD wD jD).size
        (list acc).size tu,
      Eval [mapState s (h :: l) remY (mapCtx sD nD kD wD jD) acc] (mapBody univ)
        (.cons (.cons .nil .nil)
          (mapState s ((h :: l).drop s) (remY.drop s) (mapCtx sD nD kD wD jD)
            ((toList r).reverse ++ acc))) t := by
  set remU : List Data := h :: l with hremU
  set ctx : Data := mapCtx sD nD kD wD jD with hctx
  set st : Data := mapState s remU remY ctx acc with hst
  set cU : List Data := remU.take s with hcU
  set cY : List Data := remY.take s with hcY
  set remU' : List Data := remU.drop s with hremU'
  set remY' : List Data := remY.drop s with hremY'
  obtain ⟨t₁, ht₁, h₁⟩ := pairTakeProg_runs s remU remY
  set pin : Data := .cons (ofNat s) (.cons (list remU) (list remY)) with hpin
  set pr : Data := .cons (list remU') (.cons (list remY') (.cons (list cU) (list cY))) with hpr
  set q : Data := mapQuery sD nD kD wD jD (list cU) (list cY) with hq
  have hr' : Eval [q] univ r tu := hr
  obtain ⟨t₂, ht₂, h₂⟩ := revOntoProg_runs (toList r) acc [] (r.size + (list acc).size)
    (by rw [list_toList])
  rw [list_toList] at h₂
  set acc' : List Data := (toList r).reverse ++ acc with hacc'
  have run : Eval [st] (mapBody univ) (.cons (.cons .nil .nil) (mapState s remU' remY' ctx acc')) _ :=
    Eval.elim_cons (env := [st]) (i := 0) (n := .nil) (a := ofNat s)
      (b := .cons (list remU) (.cons (list remY) (.cons ctx (list acc)))) (by simp [hst, mapState])
      (Eval.elim_cons (i := 1) (n := .nil) (a := list remU)
        (b := .cons (list remY) (.cons ctx (list acc))) (by simp)
        (Eval.elim_cons (i := 1) (n := .nil) (a := list remY) (b := .cons ctx (list acc)) (by simp)
          (Eval.elim_cons (i := 1) (n := .nil) (a := ctx) (b := list acc) (by simp)
            (Eval.elim_cons (i := 4) (n := .cons .nil (.var 1)) (a := h) (b := list l)
              (by simp [hremU])
              (Eval.let_ (Eval.cons (Eval.var_of_get (i := 8) (v := ofNat s) (by simp))
                  (Eval.cons (Eval.var_of_get (i := 6) (v := list remU) (by simp [hremU]))
                    (Eval.var_of_get (i := 4) (v := list remY) (by simp))))
                (Eval.let_ (callVar_eval pairTakeProg_wellScoped (i := 0) (v := pin) (by simp [hpin]) h₁)
                  (Eval.elim_cons (i := 0) (n := .nil) (a := list remU')
                    (b := .cons (list remY') (.cons (list cU) (list cY))) (by simp [hpr])
                    (Eval.elim_cons (i := 1) (n := .nil) (a := list remY')
                      (b := .cons (list cU) (list cY)) (by simp)
                      (Eval.elim_cons (i := 1) (n := .nil) (a := list cU) (b := list cY) (by simp)
                        (Eval.elim_cons (i := 10) (n := .nil) (a := sD)
                          (b := .cons nD (.cons kD (.cons wD jD))) (by simp [hctx, mapCtx])
                          (Eval.elim_cons (i := 1) (n := .nil) (a := nD)
                            (b := .cons kD (.cons wD jD)) (by simp)
                            (Eval.elim_cons (i := 1) (n := .nil) (a := kD) (b := .cons wD jD)
                              (by simp)
                              (Eval.elim_cons (i := 1) (n := .nil) (a := wD) (b := jD) (by simp)
                                (Eval.let_ (Eval.cons (Eval.var_of_get (i := 6) (v := sD) (by simp))
                                    (Eval.cons (Eval.var_of_get (i := 4) (v := nD) (by simp))
                                      (Eval.cons (Eval.var_of_get (i := 2) (v := kD) (by simp))
                                        (Eval.cons (Eval.var_of_get (i := 0) (v := wD) (by simp))
                                          (Eval.cons (Eval.var_of_get (i := 1) (v := jD) (by simp))
                                            (Eval.cons
                                              (Eval.var_of_get (i := 8) (v := list cU) (by simp))
                                              (Eval.var_of_get (i := 9) (v := list cY) (by simp))))))))
                                  (Eval.let_ (callVar_eval hU (i := 0) (v := q) (by simp [hq, mapQuery]) hr')
                                    (Eval.let_ (Eval.cons (Eval.var_of_get (i := 0) (v := r) (by simp))
                                        (Eval.var_of_get (i := 21) (v := list acc) (by simp)))
                                      (Eval.let_ (callVar_eval revOntoProg_wellScoped (i := 0)
                                          (v := .cons r (list acc)) (by simp) h₂)
                                        (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _))
                                          (Eval.cons (Eval.var_of_get (i := 28) (v := ofNat s) (by simp))
                                            (Eval.cons
                                              (Eval.var_of_get (i := 16) (v := list remU') (by simp))
                                              (Eval.cons
                                                (Eval.var_of_get (i := 14) (v := list remY') (by simp))
                                                (Eval.cons
                                                  (Eval.var_of_get (i := 22) (v := ctx) (by simp))
                                                  (Eval.var_of_get (i := 0) (v := list acc')
                                                    (by simp [hacc']))))))))))))))))))))))))
  refine ⟨_, ?_, run⟩
  have hrs : r.size ≤ tu := hr.size_le
  have hlr : (toList r).length + 1 ≤ r.size := by
    have := length_le_size_list' (toList r); rwa [list_toList] at this
  have hacc'sz : (list acc').size + 1 = r.size + (list acc).size := by
    rw [hacc', size_list_append, size_list_reverse, list_toList]
  have hU' : (list remU').size ≤ (list remU).size := size_list_drop_le s remU
  have hY' : (list remY').size ≤ (list remY).size := size_list_drop_le s remY
  have hcU : (list cU).size ≤ (list remU).size := size_list_take_le s remU
  have hcY : (list cY).size ≤ (list remY).size := size_list_take_le s remY
  have hq : q.size = sD.size + nD.size + kD.size + wD.size + jD.size + (list cU).size +
      (list cY).size + 6 := by simp [hq, mapQuery]; omega
  have hctx' : ctx.size = sD.size + nD.size + kD.size + wD.size + jD.size + 4 := by
    simp [hctx, mapCtx]; omega
  have hpin' : pin.size = 2 * s + 1 + (list remU).size + (list remY).size + 2 := by
    simp [hpin, size_ofNat]; omega
  have h₂' : ((toList r).length + 1) * (r.size + (list acc).size + 12) ≤
      (tu + 1) * (tu + (list acc).size + 12) := Nat.mul_le_mul (by omega) (by omega)
  have hpr' : pr.size = (list remU').size + (list remY').size + (list cU).size + (list cY).size + 3 := by
    simp [hpr]; omega
  simp only [size_ofNat, size_cons] at ht₁ ht₂ ⊢
  unfold mapStepCost
  omega

/-- The output of the loop from the pairs of blocks: the answers, each reversed, in reverse
order, in front of `acc`. -/
def mapAcc (f : List Data → List Data → Data) (pairs : List (List Data × List Data))
    (acc : List Data) : List Data :=
  (pairs.map fun p => (toList (f p.1 p.2)).reverse).reverse.flatten ++ acc

/-- Reversing the output with `acc = []` gives the concatenation of the answers. -/
theorem mapAcc_reverse (f : List Data → List Data → Data) (pairs : List (List Data × List Data)) :
    (mapAcc f pairs []).reverse = (pairs.map fun p => toList (f p.1 p.2)).flatten := by
  simp only [mapAcc, List.append_nil, List.reverse_flatten, List.map_reverse, List.reverse_reverse,
    List.map_map]
  congr 1
  simp [Function.comp_def]

theorem mapAcc_cons (f : List Data → List Data → Data) (p : List Data × List Data)
    (pairs : List (List Data × List Data)) (acc : List Data) :
    mapAcc f (p :: pairs) acc = mapAcc f pairs ((toList (f p.1 p.2)).reverse ++ acc) := by
  simp [mapAcc]

/-- The per-iteration budget of the loop, in a bound `Z` on the sizes in play. -/
def mapIter (Z : ℕ) : ℕ := 22 * (Z + 30) ^ 2

theorem pairTakeCost_le {s U Y Z : ℕ} (h : s + U + Y ≤ Z) :
    pairTakeCost s U Y ≤ 17 * (Z + 30) ^ 2 := by
  unfold pairTakeCost
  have h1 : (s + 1) * (U + Y + 2 * s + 21) ≤ (Z + 30) * (2 * (Z + 30)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e : (Z + 30) * (2 * (Z + 30)) = 2 * ((Z + 30) * (Z + 30)) := by ring
  rw [e] at h1
  have h2 : (U + 2) * (U + Y + 13) ≤ (Z + 30) * (Z + 30) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3 : (Y + 2) * (U + Y + 13) ≤ (Z + 30) * (Z + 30) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h4 : 4 * s + 8 * U + 8 * Y + 40 ≤ 9 * ((Z + 30) * (Z + 30)) := by nlinarith
  rw [pow_two]
  omega

theorem mapStepCost_le {s U Y C A Tu Z : ℕ} (h : s + U + Y + C + A + Tu ≤ Z) :
    mapStepCost s U Y C A Tu + 1 ≤ mapIter Z := by
  unfold mapStepCost mapIter
  have h1 := pairTakeCost_le (Z := Z) (s := s) (U := U) (Y := Y) (by omega)
  have h2 : (Tu + 1) * (Tu + A + 12) ≤ (Z + 30) * (Z + 30) := Nat.mul_le_mul (by omega) (by omega)
  have h3 : 6 * s + 6 * U + 6 * Y + 3 * C + 3 * A + 4 * Tu + 71 ≤ 4 * ((Z + 30) * (Z + 30)) := by
    nlinarith
  rw [pow_two] at h1 ⊢
  omega

/-- **The block loop.** With `f` the answer of the universal machine on each pair of blocks
that occurs, at cost at most `Tu`, and `Z` a bound on the sizes in play, the loop from
`(s, remU, remY, ctx, acc)` outputs `mapAcc f (chunkPairs s remU remY) acc` in time
`(|remU| + 1) · mapIter Z`. -/
theorem mapLoop_runs {univ : Prog} (hU : univ.WellScoped 1) {s : ℕ} (hs : 0 < s)
    (sD nD kD wD jD : Data) (f : List Data → List Data → Data) (Tu Z : ℕ) :
    ∀ (remU remY acc : List Data) (env : Env),
      (∀ p ∈ chunkPairs s hs remU remY,
        ∃ t ≤ Tu, Eval [mapQuery sD nD kD wD jD (list p.1) (list p.2)] univ (f p.1 p.2) t) →
      s + (list remU).size + (list remY).size + (mapCtx sD nD kD wD jD).size + (list acc).size +
        remU.length * (Tu + 1) + Tu ≤ Z →
      ∃ t ≤ (remU.length + 1) * mapIter Z,
        Eval (mapState s remU remY (mapCtx sD nD kD wD jD) acc :: env) (.loop (mapBody univ))
          (list (mapAcc f (chunkPairs s hs remU remY) acc)) t := by
  intro remU remY
  induction remU, remY using chunkPairs.induct s hs with
  | case1 remY =>
    intro acc env _ hZ
    obtain ⟨t, ht, h⟩ := mapBody_stop univ s remY (mapCtx sD nD kD wD jD) acc
    refine ⟨t + 1, ?_, ?_⟩
    · have : (list acc).size + 9 ≤ mapIter Z := by
        unfold mapIter; nlinarith
      simp only [List.length_nil, zero_add, one_mul]
      omega
    · simpa [chunkPairs_nil, mapAcc] using
        Eval.loop_stop (Eval.append_of_wellScoped h (mapBody_wellScoped hU) env)
  | case2 h l remY ih =>
    intro acc env hf hZ
    rw [chunkPairs_cons] at hf ⊢
    obtain ⟨tu, htu, hr⟩ := hf _ (List.mem_cons_self ..)
    obtain ⟨t₁, ht₁, h₁⟩ := mapBody_step hU s h l remY sD nD kD wD jD acc hr
    have hlen : ((h :: l).drop s).length + 1 ≤ (h :: l).length := by
      simp only [List.length_drop, List.length_cons]; omega
    set r := f ((h :: l).take s) (remY.take s) with hr'
    have hrs : r.size ≤ tu := hr.size_le
    have hacc' : (list ((toList r).reverse ++ acc)).size + 1 = r.size + (list acc).size := by
      rw [size_list_append, size_list_reverse, list_toList]
    have hZ' : s + (list ((h :: l).drop s)).size + (list (remY.drop s)).size +
        (mapCtx sD nD kD wD jD).size + (list ((toList r).reverse ++ acc)).size +
        ((h :: l).drop s).length * (Tu + 1) + Tu ≤ Z := by
      have h1 := size_list_drop_le s (h :: l)
      have h2 := size_list_drop_le s remY
      have h3 : (((h :: l).drop s).length + 1) * (Tu + 1) ≤ (h :: l).length * (Tu + 1) :=
        Nat.mul_le_mul_right _ hlen
      rw [Nat.add_mul, one_mul] at h3
      omega
    obtain ⟨t₂, ht₂, h₂⟩ := ih ((toList r).reverse ++ acc) env
      (fun p hp => hf p (List.mem_cons_of_mem _ hp)) hZ'
    refine ⟨t₁ + t₂ + 1, ?_, ?_⟩
    · have hstep : t₁ + 1 ≤ mapIter Z :=
        le_trans (Nat.add_le_add_right ht₁ 1) (mapStepCost_le (by omega))
      have h3 : (((h :: l).drop s).length + 1) * mapIter Z ≤ (h :: l).length * mapIter Z :=
        Nat.mul_le_mul_right _ hlen
      rw [Nat.add_mul, one_mul] at h3 ht₂
      rw [Nat.add_mul, one_mul]
      omega
    · rw [mapAcc_cons]
      exact Eval.loop_step (Eval.append_of_wellScoped h₁ (mapBody_wellScoped hU) env) h₂

end Prog

end MIPRE.Cost

end

/- MIPRE.Foundations.Repeat.Sampler -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The program of the repeated sampler

The sampler of `ComputeParrepVerifier` (`thm:parallel-repetition`;
`planning/repetition-verifier.md`, R3(b)) as a program of the ambient model. It is one fixed
program `repSampCore univ` — `univ` a universal machine — run through the s-m-n construction
`hardcode` on the datum `(S̄, λ, τ)`: its input is then `((S̄, λ, τ), (n, q))`, with `S̄` the
input sampler's program, `λ, τ` in binary and `q` a query. It

1. asks `S̄` for its dimension `s = s(n)`, through `univ`;
2. on the dimension query (`kind = 0`, i.e. `nil`) runs `dimProg`: the numeral `2^m s` with
   `m = τ (|λ| + |n|)`, written as `m` zero bits in front of the bits of `s` (`powBody`);
3. on any other query `(kind, w, j, u, y)` runs `lockProg`: `s` in unary, then the block loop
   `mapBody` over `u` and `y` in blocks of `s`, and the concatenation of the answers.

Every input of the form `((S̄, λ, τ), (n, d))` halts: the missing components of a malformed
`d` are `nil`, on which each `elim` stops with `nil`. The costs are explicit throughout, for
the time bound of the repeated verifier (`MIPRE.Foundations.Repeat.SamplerCost`).
-/

namespace MIPRE.Cost

open Data

namespace Prog

/-! ## The dimension branch -/

/-- On `(s, λ, n, τ)` — `s` in binary and nonzero, `λ, n` bit lists, `τ` in binary — the bits
of `2^{τ (|λ| + |n|)} s`; `nil` when `s` is `nil`. -/
def dimProg : Prog :=
  .elim 0 .nil
    (.elim 0 .nil
      (.elim 3 .nil
        (.elim 1 .nil
          (.let_ (callVar 1 toUnaryProg)
            (.let_ (.cons (.var 0) (.cons (.var 3) (.cons (.var 1) (.var 7))))
              (.loop powBody))))))

theorem dimProg_wellScoped : dimProg.WellScoped 1 := by
  simp only [dimProg, WellScoped, callVar]
  refine ⟨by omega, trivial, by omega, trivial, by omega, trivial, by omega, trivial,
    ⟨by omega, toUnaryProg_wellScoped.mono (by omega) _⟩,
    ⟨by omega, by omega, by omega, by omega⟩, by omega, powBody_wellScoped.mono (by omega) _⟩

theorem dimProg_runs_nil (r : Data) : Eval [Data.cons .nil r] dimProg .nil 3 :=
  Eval.elim_cons (i := 0) (n := .nil) (a := .nil) (b := r) (by simp)
    (Eval.elim_nil (i := 0) (by simp) (Eval.nil _))

/-- The cost of converting a numeral to unary (`toUnaryProg_runs`). -/
def toUnaryCost (n : ℕ) : ℕ :=
  (Nat.size n + 2) * ((n + 1) * (4 * n + 14) + 7 * esize n + 8 * n + 90)

/-- The cost of `dimProg` with exponent `tau`, lists of lengths `L` and sizes `Λ + N`, and a
numeral of size `Ssz`. -/
def dimCost (tau L Λ N Ssz : ℕ) : ℕ :=
  toUnaryCost tau + esize tau + powCost tau L (Λ + N + Ssz) + 2 * tau + Λ + N + Ssz + 20

theorem dimProg_runs (tau : ℕ) (bl bn : List Data) (h : Data) (l : List Data) :
    ∃ t ≤ dimCost tau (bl.length + bn.length) (list bl).size (list bn).size (list (h :: l)).size,
      Eval [Data.cons (list (h :: l)) (.cons (list bl) (.cons (list bn) (encode tau)))] dimProg
        (list (List.replicate (tau * (bl.length + bn.length)) .nil ++ (h :: l))) t := by
  set inp : Data := .cons (list (h :: l)) (.cons (list bl) (.cons (list bn) (encode tau))) with hinp
  set r2 : Data := .cons (list bn) (encode tau) with hr2
  set r : Data := .cons (list bl) r2 with hr
  obtain ⟨t₁, ht₁, h₁⟩ := toUnaryProg_runs tau
  obtain ⟨t₂, ht₂, h₂⟩ := powLoop_runs tau bl bn (h :: l)
    [ofNat tau, list bn, encode tau, list bl, r2, h, list l, list (h :: l), r, inp]
  have run : Eval [inp] dimProg (list (List.replicate (tau * (bl.length + bn.length)) .nil ++ (h :: l))) _ :=
    Eval.elim_cons (env := [inp]) (i := 0) (n := .nil) (a := list (h :: l)) (b := r)
      (by simp [hinp, hr, hr2])
      (Eval.elim_cons (i := 0) (n := .nil) (a := h) (b := list l) (by simp)
        (Eval.elim_cons (i := 3) (n := .nil) (a := list bl) (b := r2) (by simp [hr])
          (Eval.elim_cons (i := 1) (n := .nil) (a := list bn) (b := encode tau) (by simp [hr2])
            (Eval.let_ (callVar_eval toUnaryProg_wellScoped (i := 1) (v := encode tau) (by simp) h₁)
              (Eval.let_ (Eval.cons (Eval.var_of_get (i := 0) (v := ofNat tau) (by simp))
                  (Eval.cons (Eval.var_of_get (i := 3) (v := list bl) (by simp))
                    (Eval.cons (Eval.var_of_get (i := 1) (v := list bn) (by simp))
                      (Eval.var_of_get (i := 7) (v := list (h :: l)) (by simp)))))
                h₂)))))
  refine ⟨_, ?_, run⟩
  unfold dimCost toUnaryCost
  have : (encode tau : Data).size = esize tau := rfl
  simp only [size_ofNat, this]
  omega

/-! ## The block branch -/

/-- On `(S̄, n, s, kind, w, j, u, y)` — `s` in binary — the concatenation of the answers of
`S̄` on the blocks of `u` and `y`, through `univ`; `nil` when `s = 0`. -/
def lockProg (univ : Prog) : Prog :=
  .elim 0 .nil
    (.elim 1 .nil
      (.elim 1 .nil
        (.elim 1 .nil
          (.elim 1 .nil
            (.elim 1 .nil
              (.elim 1 .nil
                (.let_ (callVar 8 toUnaryProg)
                  (.elim 0 .nil
                    (.let_ (.cons (.var 15) (.cons (.var 13) (.cons (.var 9)
                        (.cons (.var 7) (.var 5)))))
                      (.let_ (.cons (.var 3) (.cons (.var 4) (.cons (.var 5) (.cons (.var 0) .nil))))
                        (.let_ (.loop (mapBody univ))
                          (callVar 0 revProg))))))))))))

theorem lockProg_wellScoped {univ : Prog} (hU : univ.WellScoped 1) :
    (lockProg univ).WellScoped 1 := by
  simp only [lockProg, WellScoped, callVar]
  refine ⟨by omega, trivial, by omega, trivial, by omega, trivial, by omega, trivial, by omega,
    trivial, by omega, trivial, by omega, trivial, ⟨by omega, toUnaryProg_wellScoped.mono (by omega) _⟩,
    by omega, trivial, ⟨by omega, by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega, trivial⟩, ⟨by omega, (mapBody_wellScoped hU).mono (by omega) _⟩,
    by omega, revProg_wellScoped.mono (by omega) _⟩

/-- The input of `lockProg`. -/
def lockInput (sD nD sz kD wD jD uD yD : Data) : Data :=
  .cons sD (.cons nD (.cons sz (.cons kD (.cons wD (.cons jD (.cons uD yD))))))

theorem lockProg_runs_zero (univ : Prog) (sD nD kD wD jD uD yD : Data) :
    ∃ t ≤ esize (0 : ℕ) + toUnaryCost 0 + sD.size + nD.size + kD.size + wD.size + jD.size +
        uD.size + yD.size + 30,
      Eval [lockInput sD nD (encode 0) kD wD jD uD yD] (lockProg univ) .nil t := by
  obtain ⟨t₁, ht₁, h₁⟩ := toUnaryProg_runs 0
  set inp := lockInput sD nD (encode 0) kD wD jD uD yD with hinp
  have run : Eval [inp] (lockProg univ) .nil _ :=
    Eval.elim_cons (env := [inp]) (i := 0) (n := .nil) (a := sD)
      (b := .cons nD (.cons (encode 0) (.cons kD (.cons wD (.cons jD (.cons uD yD))))))
      (by simp [hinp, lockInput])
      (Eval.elim_cons (i := 1) (n := .nil) (a := nD)
        (b := .cons (encode 0) (.cons kD (.cons wD (.cons jD (.cons uD yD))))) (by simp)
        (Eval.elim_cons (i := 1) (n := .nil) (a := encode 0)
          (b := .cons kD (.cons wD (.cons jD (.cons uD yD)))) (by simp)
          (Eval.elim_cons (i := 1) (n := .nil) (a := kD) (b := .cons wD (.cons jD (.cons uD yD)))
            (by simp)
            (Eval.elim_cons (i := 1) (n := .nil) (a := wD) (b := .cons jD (.cons uD yD)) (by simp)
              (Eval.elim_cons (i := 1) (n := .nil) (a := jD) (b := .cons uD yD) (by simp)
                (Eval.elim_cons (i := 1) (n := .nil) (a := uD) (b := yD) (by simp)
                  (Eval.let_ (callVar_eval toUnaryProg_wellScoped (i := 8) (v := encode 0) (by simp) h₁)
                    (Eval.elim_nil (i := 0) (by simp [ofNat]) (Eval.nil _)))))))))
  refine ⟨_, ?_, run⟩
  unfold toUnaryCost
  have : (encode 0 : Data).size = esize 0 := rfl
  simp only [this]
  omega

/-- The cost of `lockProg` at dimension `s`, context pieces of total size `C`, vectors of
sizes `U, Y`, and a bound `Z` on the sizes in the loop. -/
def lockCost (s C U Y Z : ℕ) : ℕ :=
  esize s + toUnaryCost s + 4 * C + 4 * s + 4 * U + 4 * Y + (U + 1) * mapIter Z +
    (Z + 2) * (Z + 13) + 3 * Z + 60

theorem length_chunkPairs_le (s : ℕ) (hs : 0 < s) (l y : List Data) :
    (chunkPairs s hs l y).length ≤ l.length := by
  induction l, y using chunkPairs.induct s hs with
  | case1 y => simp [chunkPairs_nil]
  | case2 h l y ih =>
    rw [chunkPairs_cons, List.length_cons]
    have := ih
    simp only [List.length_drop, List.length_cons] at this ⊢
    omega

theorem size_list_flatten_le : ∀ (L : List (List Data)) (B : ℕ),
    (∀ l ∈ L, (list l).size ≤ B + 1) → (list L.flatten).size ≤ L.length * B + 1
  | [], _, _ => by simp
  | l :: L, B, hL => by
    have h1 := hL l (List.mem_cons_self ..)
    have h2 := size_list_flatten_le L B fun l' hl' => hL l' (List.mem_cons_of_mem _ hl')
    have h3 := size_list_append l L.flatten
    rw [List.flatten_cons, List.length_cons, Nat.succ_mul]
    omega

theorem size_list_mapAcc_le (f : List Data → List Data → Data) (pairs : List (List Data × List Data))
    (Tu : ℕ) (hf : ∀ p ∈ pairs, (f p.1 p.2).size ≤ Tu) :
    (list (mapAcc f pairs [])).size ≤ pairs.length * Tu + 1 := by
  unfold mapAcc
  rw [List.append_nil]
  have := size_list_flatten_le ((pairs.map fun p => (toList (f p.1 p.2)).reverse).reverse) Tu
    (fun l hl => by
      rw [List.mem_reverse, List.mem_map] at hl
      obtain ⟨p, hp, rfl⟩ := hl
      rw [size_list_reverse, list_toList]
      exact (hf p hp).trans (Nat.le_succ _))
  simpa using this

/-- `lockProg` on a nonzero dimension: the block loop, then the reversal. -/
theorem lockProg_runs {univ : Prog} (hU : univ.WellScoped 1) {s : ℕ} (hs : 0 < s)
    (sD nD kD wD jD : Data) (u y : List Data) (f : List Data → List Data → Data) (Tu Z : ℕ)
    (hf : ∀ p ∈ chunkPairs s hs u y,
      ∃ t ≤ Tu, Eval [mapQuery sD nD kD wD jD (list p.1) (list p.2)] univ (f p.1 p.2) t)
    (hZ : s + (list u).size + (list y).size + (mapCtx sD nD kD wD jD).size + 1 +
      u.length * (Tu + 1) + Tu ≤ Z) :
    ∃ t ≤ lockCost s (mapCtx sD nD kD wD jD).size (list u).size (list y).size Z,
      Eval [lockInput sD nD (encode s) kD wD jD (list u) (list y)] (lockProg univ)
        (list ((chunkPairs s hs u y).map fun p => toList (f p.1 p.2)).flatten) t := by
  obtain ⟨t₁, ht₁, h₁⟩ := toUnaryProg_runs s
  set inp := lockInput sD nD (encode s) kD wD jD (list u) (list y) with hinp
  set ctx := mapCtx sD nD kD wD jD with hctx
  set B6 : Data := .cons (list u) (list y) with hB6
  set B5 : Data := .cons jD B6 with hB5
  set B4 : Data := .cons wD B5 with hB4
  set B3 : Data := .cons kD B4 with hB3
  set B2 : Data := .cons (encode s) B3 with hB2
  set B1 : Data := .cons nD B2 with hB1
  obtain ⟨s', hs'⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have hus : ofNat s = .cons .nil (ofNat s') := by rw [hs']; rfl
  obtain ⟨t₂, ht₂, h₂⟩ := mapLoop_runs hU hs sD nD kD wD jD f Tu Z u y []
    [ctx, .nil, ofNat s', ofNat s, list u, list y, jD, B6, wD, B5, kD, B4, encode s, B3, nD, B2,
      sD, B1, inp] hf (by simp only [list_nil, size_nil]; omega)
  set res := mapAcc f (chunkPairs s hs u y) [] with hres
  obtain ⟨t₃, ht₃, h₃⟩ := revProg_runs res
  rw [mapAcc_reverse] at h₃
  have run : Eval [inp] (lockProg univ)
      (list ((chunkPairs s hs u y).map fun p => toList (f p.1 p.2)).flatten) _ :=
    Eval.elim_cons (env := [inp]) (i := 0) (n := .nil) (a := sD) (b := B1)
      (by simp [hinp, lockInput, hB1, hB2, hB3, hB4, hB5, hB6])
      (Eval.elim_cons (i := 1) (n := .nil) (a := nD) (b := B2) (by simp [hB1])
        (Eval.elim_cons (i := 1) (n := .nil) (a := encode s) (b := B3) (by simp [hB2])
          (Eval.elim_cons (i := 1) (n := .nil) (a := kD) (b := B4) (by simp [hB3])
            (Eval.elim_cons (i := 1) (n := .nil) (a := wD) (b := B5) (by simp [hB4])
              (Eval.elim_cons (i := 1) (n := .nil) (a := jD) (b := B6) (by simp [hB5])
                (Eval.elim_cons (i := 1) (n := .nil) (a := list u) (b := list y) (by simp [hB6])
                  (Eval.let_ (callVar_eval toUnaryProg_wellScoped (i := 8) (v := encode s) (by simp) h₁)
                    (Eval.elim_cons (i := 0) (n := .nil) (a := .nil) (b := ofNat s') (by simp [hus])
                      (Eval.let_ (Eval.cons (Eval.var_of_get (i := 15) (v := sD) (by simp))
                          (Eval.cons (Eval.var_of_get (i := 13) (v := nD) (by simp))
                            (Eval.cons (Eval.var_of_get (i := 9) (v := kD) (by simp))
                              (Eval.cons (Eval.var_of_get (i := 7) (v := wD) (by simp))
                                (Eval.var_of_get (i := 5) (v := jD) (by simp))))))
                        (Eval.let_ (Eval.cons (Eval.var_of_get (i := 3) (v := ofNat s) (by simp))
                            (Eval.cons (Eval.var_of_get (i := 4) (v := list u) (by simp))
                              (Eval.cons (Eval.var_of_get (i := 5) (v := list y) (by simp))
                                (Eval.cons (Eval.var_of_get (i := 0) (v := ctx) (by simp [hctx, mapCtx]))
                                  (Eval.nil _)))))
                          (Eval.let_ h₂
                            (callVar_eval revProg_wellScoped (i := 0) (v := list res) (by simp [hres])
                              h₃))))))))))))
  refine ⟨_, ?_, run⟩
  have hres_sz : (list res).size ≤ u.length * Tu + 1 := by
    refine (size_list_mapAcc_le f _ Tu fun p hp => ?_).trans ?_
    · obtain ⟨t, ht, h⟩ := hf p hp
      exact h.size_le.trans ht
    · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (length_chunkPairs_le s hs u y)) 1
  have hres_len : res.length + 1 ≤ (list res).size := length_le_size_list' res
  have hZ' : u.length * Tu + 1 ≤ Z := by
    have : u.length * Tu ≤ u.length * (Tu + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    omega
  have h₃' : (res.length + 1 + 1) * ((list res).size + 1 + 12) ≤ (Z + 2) * (Z + 13) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hctx' : ctx.size = sD.size + nD.size + kD.size + wD.size + jD.size + 4 := by
    simp [hctx, mapCtx]; omega
  have he : (encode s : Data).size = esize s := rfl
  have ht₂' : (u.length + 1) * mapIter Z ≤ ((list u).size + 1) * mapIter Z :=
    Nat.mul_le_mul_right _ (by have := length_le_size_list' u; omega)
  unfold lockCost toUnaryCost
  simp only [size_ofNat, he] at ht₁ ⊢
  rw [hctx']
  omega

/-! ## The core program -/

/-- The dispatch on the kind of the query, in the environment `coreEnv`: `dimProg` on
`(s, λ, n, τ)` when the kind is `nil`, `lockProg` on `(S̄, n, s, kind, rest)` otherwise. -/
def coreDispatch (univ : Prog) : Prog :=
  .elim 3 .nil
    (.elim 0
      (.let_ (.cons (.var 2) (.cons (.var 6) (.cons (.var 4) (.var 7)))) (callVar 0 dimProg))
      (.let_ (.cons (.var 10) (.cons (.var 6) (.cons (.var 4) (.cons (.var 2) (.var 3)))))
        (callVar 0 (lockProg univ))))

theorem coreDispatch_wellScoped {univ : Prog} (hU : univ.WellScoped 1) :
    (coreDispatch univ).WellScoped 11 := by
  simp only [coreDispatch, WellScoped, callVar]
  refine ⟨by omega, trivial, by omega,
    ⟨⟨by omega, by omega, by omega, by omega⟩, by omega, dimProg_wellScoped.mono (by omega) _⟩,
    ⟨by omega, by omega, by omega, by omega, by omega⟩, by omega,
    (lockProg_wellScoped hU).mono (by omega) _⟩

/-- The core of the repeated sampler, before the s-m-n construction: on
`((S̄, λ, τ), (n, q))`, the dimension of `S̄` at `n` through `univ`, then the dispatch. -/
def repSampCore (univ : Prog) : Prog :=
  .elim 0 .nil
    (.elim 0 .nil
      (.elim 1 .nil
        (.elim 5 .nil
          (.let_ (.cons (.var 4) (.cons (.var 0) (.const (encode CL.Sampler.Query.dimension))))
            (.let_ (callVar 0 univ) (coreDispatch univ))))))

theorem repSampCore_wellScoped {univ : Prog} (hU : univ.WellScoped 1) :
    (repSampCore univ).WellScoped 1 := by
  simp only [repSampCore, WellScoped, callVar]
  refine ⟨by omega, trivial, by omega, trivial, by omega, trivial, by omega, trivial,
    ⟨by omega, by omega, trivial⟩, ⟨by omega, hU.mono (by omega) _⟩, coreDispatch_wellScoped hU⟩

/-- The hardcoded datum `(S̄, λ, τ)`. -/
def sampParams (sD lD tD : Data) : Data := .cons sD (.cons lD tD)

/-- The size of the encoded dimension query. -/
theorem size_encode_dimension : (encode CL.Sampler.Query.dimension : Data).size = 9 := rfl

/-- The environment of the dispatch: the dimension `sz`, the dimension query, `n`, the query
`d`, `λ`, `τ`, `S̄`, and the input's spine. -/
def coreEnv (sD lD tD nD d sz : Data) : Env :=
  [sz, .cons sD (.cons nD (encode CL.Sampler.Query.dimension)), nD, d, lD, tD, sD,
    .cons lD tD, sampParams sD lD tD, .cons nD d, .cons (sampParams sD lD tD) (.cons nD d)]

/-- The common prefix of the core: the input taken apart and the dimension query answered,
then the dispatch. -/
theorem repSampCore_prefix {univ : Prog} (hU : univ.WellScoped 1) (sD lD tD nD d : Data)
    {sz : Data} {td : ℕ}
    (hdim : Eval [Data.cons sD (.cons nD (encode CL.Sampler.Query.dimension))] univ sz td)
    {r : Data} {t : ℕ} (hc : Eval (coreEnv sD lD tD nD d sz) (coreDispatch univ) r t) :
    Eval [Data.cons (sampParams sD lD tD) (.cons nD d)] (repSampCore univ) r
      (t + td + 2 * (sD.size + nD.size) + 32) := by
  have run : Eval [Data.cons (sampParams sD lD tD) (.cons nD d)] (repSampCore univ) r _ :=
    Eval.elim_cons (env := [Data.cons (sampParams sD lD tD) (.cons nD d)]) (i := 0) (n := .nil)
      (a := sampParams sD lD tD) (b := .cons nD d) (by simp)
      (Eval.elim_cons (i := 0) (n := .nil) (a := sD) (b := .cons lD tD) (by simp [sampParams])
        (Eval.elim_cons (i := 1) (n := .nil) (a := lD) (b := tD) (by simp)
          (Eval.elim_cons (i := 5) (n := .nil) (a := nD) (b := d) (by simp)
            (Eval.let_ (Eval.cons (Eval.var_of_get (i := 4) (v := sD) (by simp))
                (Eval.cons (Eval.var_of_get (i := 0) (v := nD) (by simp)) (Eval.const _ _)))
              (Eval.let_ (callVar_eval hU (i := 0)
                  (v := .cons sD (.cons nD (encode CL.Sampler.Query.dimension))) (by simp) hdim)
                hc)))))
  refine run.cast_cost ?_
  simp only [size_cons, size_encode_dimension]
  omega

/-- The dispatch on an empty query: `nil`. -/
theorem coreDispatch_nil (univ : Prog) (sD lD tD nD sz : Data) :
    Eval (coreEnv sD lD tD nD .nil sz) (coreDispatch univ) .nil 2 :=
  Eval.elim_nil (i := 3) (by simp [coreEnv]) (Eval.nil _)

/-- The dispatch on a dimension query (kind `nil`): `dimProg` on `(sz, λ, n, τ)`. -/
theorem coreDispatch_dim (univ : Prog) (sD lD tD nD qr sz : Data) {r : Data} {t : ℕ}
    (hd : Eval [Data.cons sz (.cons lD (.cons nD tD))] dimProg r t) :
    Eval (coreEnv sD lD tD nD (.cons .nil qr) sz) (coreDispatch univ) r
      (t + 2 * (sz.size + lD.size + nD.size + tD.size) + 15) := by
  have run : Eval (coreEnv sD lD tD nD (.cons .nil qr) sz) (coreDispatch univ) r _ :=
    Eval.elim_cons (i := 3) (n := .nil) (a := .nil) (b := qr) (by simp [coreEnv])
      (Eval.elim_nil (i := 0) (by simp)
        (Eval.let_ (Eval.cons (Eval.var_of_get (i := 2) (v := sz) (by simp [coreEnv]))
            (Eval.cons (Eval.var_of_get (i := 6) (v := lD) (by simp [coreEnv]))
              (Eval.cons (Eval.var_of_get (i := 4) (v := nD) (by simp [coreEnv]))
                (Eval.var_of_get (i := 7) (v := tD) (by simp [coreEnv])))))
          (callVar_eval dimProg_wellScoped (i := 0) (v := .cons sz (.cons lD (.cons nD tD)))
            (by simp) hd)))
  refine run.cast_cost ?_
  simp only [size_cons]
  omega

/-- The dispatch on a query of nonzero kind: `lockProg` on `(S̄, n, sz, kind, rest)`. -/
theorem coreDispatch_lock {univ : Prog} (hU : univ.WellScoped 1) (sD lD tD nD k₀ k₁ qr sz : Data)
    {r : Data} {t : ℕ}
    (hl : Eval [Data.cons sD (.cons nD (.cons sz (.cons (.cons k₀ k₁) qr)))] (lockProg univ) r t) :
    Eval (coreEnv sD lD tD nD (.cons (.cons k₀ k₁) qr) sz) (coreDispatch univ) r
      (t + 2 * (sD.size + nD.size + sz.size + k₀.size + k₁.size + qr.size) + 20) := by
  have run : Eval (coreEnv sD lD tD nD (.cons (.cons k₀ k₁) qr) sz) (coreDispatch univ) r _ :=
    Eval.elim_cons (i := 3) (n := .nil) (a := .cons k₀ k₁) (b := qr) (by simp [coreEnv])
      (Eval.elim_cons (i := 0) (a := k₀) (b := k₁) (by simp)
        (Eval.let_ (Eval.cons (Eval.var_of_get (i := 10) (v := sD) (by simp [coreEnv]))
            (Eval.cons (Eval.var_of_get (i := 6) (v := nD) (by simp [coreEnv]))
              (Eval.cons (Eval.var_of_get (i := 4) (v := sz) (by simp [coreEnv]))
                (Eval.cons (Eval.var_of_get (i := 2) (v := .cons k₀ k₁) (by simp [coreEnv]))
                  (Eval.var_of_get (i := 3) (v := qr) (by simp [coreEnv]))))))
          (callVar_eval (lockProg_wellScoped hU) (i := 0)
            (v := .cons sD (.cons nD (.cons sz (.cons (.cons k₀ k₁) qr)))) (by simp) hl)))
  refine run.cast_cost ?_
  simp only [size_cons]
  omega

end Prog

end MIPRE.Cost

end


