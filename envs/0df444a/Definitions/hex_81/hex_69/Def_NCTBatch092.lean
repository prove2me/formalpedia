-- Prove2me | Definitions.hex_81.hex_69.Def_NCTBatch092
-- name    : NCTBatch092
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:22:19.04382+00:00
-- url     : https://prove2.me/theorems/81695e90-fb57-5b5c-be5c-e5bc66cdd46f
-- title:
--   Lists and padding for the repeated verifier
-- statement:
--   Polynomial time operations on lists organize the answers of the repeated verifier. Padding the list of constraints makes the output format uniform across different question pairs.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Tailored/Repeat/LpLists.lean
--   Companion modules in the same revision include MIPRE.Tailored.Repeat.Lists.

import Definitions.hex_7b.hex_65.Def_NCTBatch086
import Definitions.hex_9b.hex_64.Def_NCTBatch078
import Definitions.hex_b5.hex_c5.Def_NCTBatch081

/- MIPRE.Tailored.Repeat.Lists -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# List functions in polynomial time for the repeated tailored verifier

The pure stages of the repeated programs (issue #280) cut questions and answers into blocks and
put the coordinates' outputs together. The functions they need, as `PolyTimeFun`s:

* `flattenF`, the concatenation of a list of lists;
* `blocksF`, the `k` blocks of `s` elements of a list (`blocks`), with `s` and `k` in unary;
* `cutF`, a list cut into consecutive pieces of given lengths (`cut`), the lengths in unary.
-/

namespace MIPRE.Tailored.RepProg

open Cost Cost.PolyTimeFun Polynomial

variable {α : Type*} [SizedEncoding α]

theorem esize_drop_le (l : List α) (n : ℕ) : esize (l.drop n) ≤ esize l := by
  have h := esize_list_append (l.take n) (l.drop n)
  rw [List.take_append_drop] at h
  have := esize_pos (l.take n)
  omega

theorem esize_take_le (l : List α) (n : ℕ) : esize (l.take n) ≤ esize l := by
  have h := esize_list_append (l.take n) (l.drop n)
  rw [List.take_append_drop] at h
  have := esize_pos (l.drop n)
  omega

/-! ## Concatenation -/

/-- The concatenation of a list of lists. -/
noncomputable def flattenF : PolyTimeFun (List (List α)) (List α) :=
  congr ((foldlAdd append X (by
    intro l r
    have h := esize_list_append l r
    simp only [append_apply, eval_X]
    omega)).comp ((PolyTimeFun.id _).pair (const []))) List.flatten (by
      intro l
      change l.foldl (fun a b => a ++ b) [] = l.flatten
      simpa using (List.foldl_append_eq_append (l := l) (l' := []) (f := fun b => b)))

@[simp] theorem flattenF_apply (l : List (List α)) : flattenF l = l.flatten := rfl

/-! ## Blocks of equal length -/

/-- The `k` blocks of `s` elements of `l`: its `i`-th block is `chunk s i l`. -/
def blocks (l : List α) (s k : ℕ) : List (List α) := List.ofFn fun i : Fin k => Cost.Data.chunk s i l

@[simp] theorem length_blocks (l : List α) (s k : ℕ) : (blocks l s k).length = k := by
  simp [blocks]

/-- The step of the block cutter: drop a block. -/
noncomputable def dropStepF : PolyTimeFun (List α × Unary) (List α × Unary) := drop.pair snd

@[simp] theorem dropStepF_apply (p : List α × Unary) :
    dropStepF p = (p.1.drop p.2.length, p.2) := rfl

theorem iterate_dropStepF (p : List α × Unary) (i : ℕ) :
    (dropStepF : List α × Unary → List α × Unary)^[i] p = (p.1.drop (i * p.2.length), p.2) := by
  induction i generalizing p with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [dropStepF_apply, List.drop_drop]
    congr 2
    ring

/-- The `k` blocks of `s` elements, with `s` and `k` in unary. -/
noncomputable def blocksF : PolyTimeFun ((List α × Unary) × Unary) (List (List α)) :=
  congr ((map take).comp ((recordIteratesProg dropStepF X (by
      rintro i ⟨l, u⟩
      rw [iterate_dropStepF]
      simp only [esize_prod, eval_X]
      have := esize_drop_le l (i * u.length)
      omega)).comp (snd.pair fst)))
    (fun p => blocks p.1.1 p.1.2.length p.2.length) (by
      rintro ⟨⟨l, us⟩, uk⟩
      simp only [comp_apply, pair_apply, snd_apply, fst_apply, recordIteratesProg_apply,
        map_apply, recordIterates, blocks, List.map_ofFn]
      congr 1
      funext i
      simp [iterate_dropStepF, Cost.Data.chunk])

@[simp] theorem blocksF_apply (l : List α) (us uk : Unary) :
    blocksF ((l, us), uk) = blocks l us.length uk.length := congr_apply _ _ _ _

/-! ## Consecutive pieces of given lengths -/

/-- `l` cut into consecutive pieces of the lengths `ns`; the pieces past the end of `l` are
short or empty. -/
def cut (l : List α) : List ℕ → List (List α)
  | [] => []
  | n :: ns => l.take n :: cut (l.drop n) ns

end MIPRE.Tailored.RepProg

end

/- MIPRE.Tailored.Repeat.LpLists -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The padding of the repeated linear-constraints processor, in polynomial time

The processor of the repeated tailored verifier (issue #280) pads each coordinate's constraints
to all the variables (`TailoredGame.padCons`). The padding of a constraint is determined by
twelve lengths — before, at and after the coordinate, for the readable and the linear variables
of each question — which the program holds in unary:

* `padWithL p c`, the padding of `c` by the twelve lengths `p`, and `padWithF`;
* `triples L`, for every position `i` of a list of lengths, the sum of the lengths before it, its
  own and the sum of those after it, and `triplesF`;
* `padData`, the twelve lengths of every coordinate from the four lists of lengths.
-/

namespace MIPRE.Tailored.RepProg

open Cost Cost.PolyTimeFun Polynomial

/-! ## The padding -/

/-- The padding of `c` by twelve lengths `p`: readable before/at/after for the first question,
linear before/at/after, then the same for the second question. -/
def padWithL (p : List Unary) (c : BitStr) : BitStr :=
  List.replicate (p.getD 0 []).length false ++ c.take (p.getD 1 []).length ++
    List.replicate (p.getD 2 []).length false ++ List.replicate (p.getD 3 []).length false ++
    (c.drop (p.getD 1 []).length).take (p.getD 4 []).length ++
    List.replicate (p.getD 5 []).length false ++ List.replicate (p.getD 6 []).length false ++
    (c.drop ((p.getD 1 []).length + (p.getD 4 []).length)).take (p.getD 7 []).length ++
    List.replicate (p.getD 8 []).length false ++ List.replicate (p.getD 9 []).length false ++
    (c.drop ((p.getD 1 []).length + (p.getD 4 []).length + (p.getD 7 []).length)).take
      (p.getD 10 []).length ++
    List.replicate (p.getD 11 []).length false ++
    c.drop ((p.getD 1 []).length + (p.getD 4 []).length +
      ((p.getD 7 []).length + (p.getD 10 []).length))

section Pieces

variable {ι : Type} [SizedEncoding ι]

/-- Concatenation of two computed lists. -/
noncomputable def appF {α : Type} [SizedEncoding α] (F G : PolyTimeFun ι (List α)) :
    PolyTimeFun ι (List α) :=
  append.comp (F.pair G)

@[simp] theorem appF_apply {α : Type} [SizedEncoding α] (F G : PolyTimeFun ι (List α)) (a : ι) :
    appF F G a = F a ++ G a := rfl

end Pieces

/-- The `j`-th length. -/
noncomputable def lenAt (j : ℕ) : PolyTimeFun (BitStr × List Unary) Unary := (nthD [] j).comp snd

@[simp] theorem lenAt_apply (j : ℕ) (q : BitStr × List Unary) : lenAt j q = q.2.getD j [] := by
  simp [lenAt]

/-- `j` zeros, the `j`-th length. -/
noncomputable def zerosAt (j : ℕ) : PolyTimeFun (BitStr × List Unary) BitStr :=
  replicate.comp ((lenAt j).pair (const false))

@[simp] theorem zerosAt_apply (j : ℕ) (q : BitStr × List Unary) :
    zerosAt j q = List.replicate (q.2.getD j []).length false := by
  simp [zerosAt]

/-- The constraint without its first `u` coefficients, kept to its next `v`. -/
noncomputable def sliceF (u v : PolyTimeFun (BitStr × List Unary) Unary) :
    PolyTimeFun (BitStr × List Unary) BitStr :=
  take.comp ((drop.comp (fst.pair u)).pair v)

@[simp] theorem sliceF_apply (u v : PolyTimeFun (BitStr × List Unary) Unary)
    (q : BitStr × List Unary) : sliceF u v q = (q.1.drop (u q).length).take (v q).length := by
  simp [sliceF]

/-- **The padding, in polynomial time**, on `(c, p)`. -/
noncomputable def padWithF : PolyTimeFun (BitStr × List Unary) BitStr :=
  congr
    (appF (appF (appF (appF (appF (appF (appF (appF (appF (appF (appF (appF
      (zerosAt 0) (sliceF (const []) (lenAt 1))) (zerosAt 2)) (zerosAt 3))
      (sliceF (lenAt 1) (lenAt 4))) (zerosAt 5)) (zerosAt 6))
      (sliceF (appF (lenAt 1) (lenAt 4)) (lenAt 7))) (zerosAt 8)) (zerosAt 9))
      (sliceF (appF (appF (lenAt 1) (lenAt 4)) (lenAt 7)) (lenAt 10))) (zerosAt 11))
      (drop.comp (fst.pair (appF (appF (lenAt 1) (lenAt 4)) (appF (lenAt 7) (lenAt 10))))))
    (fun q => padWithL q.2 q.1) (by
      rintro ⟨c, p⟩
      simp [padWithL, Nat.add_assoc])

@[simp] theorem padWithF_apply (c : BitStr) (p : List Unary) : padWithF (c, p) = padWithL p c :=
  congr_apply _ _ _ _

/-! ## Before, at and after -/

/-- The step of the scan: move the head of the remaining lengths onto the accumulated sum. -/
noncomputable def scanStepF : PolyTimeFun (Unary × List Unary) (Unary × List Unary) :=
  (append.comp (fst.pair ((headD []).comp snd))).pair (tail.comp snd)

@[simp] theorem scanStepF_apply (q : Unary × List Unary) :
    scanStepF q = (q.1 ++ q.2.headD [], q.2.tail) := by
  simp [scanStepF]

theorem iterate_scanStepF (L : List Unary) (acc : Unary) (i : ℕ) :
    (scanStepF : Unary × List Unary → Unary × List Unary)^[i] (acc, L) =
      (acc ++ (L.take i).flatten, L.drop i) := by
  induction i generalizing acc L with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, scanStepF_apply, ih]
    cases L with
    | nil => simp
    | cons u L => simp [List.take_succ_cons, List.drop_succ_cons, List.append_assoc]

theorem esize_flatten_unary_le (L : List Unary) : esize L.flatten ≤ esize L := by
  induction L with
  | nil => simp
  | cons u L ih =>
    rw [List.flatten_cons, esize_list_cons]
    have := esize_list_append u L.flatten
    omega

theorem esize_scan_le (L : List Unary) (acc : Unary) (i : ℕ) :
    esize (acc ++ (L.take i).flatten, L.drop i) ≤ 2 * esize (acc, L) := by
  have h1 := esize_list_append acc (L.take i).flatten
  have h2 := esize_flatten_unary_le (L.take i)
  have h3 := esize_take_le L i
  have h4 := esize_drop_le L i
  simp only [esize_prod] at *
  omega

/-- The sum before, the length at and the sum after the position of a scan state. -/
def tripleOut (q : Unary × List Unary) : List Unary := [q.1, q.2.headD [], q.2.tail.flatten]

noncomputable def tripleOutF : PolyTimeFun (Unary × List Unary) (List Unary) :=
  congr (cons fst (cons ((headD []).comp snd) (cons (flattenF.comp (tail.comp snd)) (const []))))
    tripleOut (by rintro ⟨a, L⟩; simp [tripleOut])

/-- **Before, at and after** every position of a list of lengths. -/
def triples (L : List Unary) : List (List Unary) :=
  List.ofFn fun i : Fin L.length => [(L.take i).flatten, L.getD i [], (L.drop (i + 1)).flatten]

noncomputable def triplesF : PolyTimeFun (List Unary) (List (List Unary)) :=
  congr ((map tripleOutF).comp ((recordIteratesProg scanStepF (C 2 * X) (by
      rintro i ⟨acc, L⟩
      rw [iterate_scanStepF]
      simpa using esize_scan_le L acc i)).comp (length.pair ((const []).pair (PolyTimeFun.id _)))))
    triples (by
      intro L
      simp only [comp_apply, pair_apply, length_apply, const_apply, id_apply,
        recordIteratesProg_apply, map_apply, recordIterates, List.map_ofFn, triples, length_unary]
      congr 1
      funext i
      simp only [Function.comp_apply, iterate_scanStepF, List.nil_append]
      simp [tripleOutF, tripleOut, List.tail_drop, List.headD_eq_head?_getD, List.head?_drop,
        List.getD_eq_getElem?_getD])

@[simp] theorem triplesF_apply (L : List Unary) : triplesF L = triples L := congr_apply _ _ _ _

/-- The twelve lengths of every coordinate, from the readable and linear lengths of the two
questions' coordinates. -/
def padData (LRx LLx LRy LLy : List Unary) : List (List Unary) :=
  (((triples LRx).zip (triples LLx)).zip ((triples LRy).zip (triples LLy))).map
    fun q => q.1.1 ++ q.1.2 ++ (q.2.1 ++ q.2.2)

end MIPRE.Tailored.RepProg

end


