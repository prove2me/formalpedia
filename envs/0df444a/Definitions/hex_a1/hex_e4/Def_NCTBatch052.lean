-- Prove2me | Definitions.hex_a1.hex_e4.Def_NCTBatch052
-- name    : NCTBatch052
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:11:08.042224+00:00
-- url     : https://prove2.me/theorems/a1e4a3ec-9a3e-501e-861f-db3869f0efb8
-- title:
--   Linear constraints on windows of the answers
-- statement:
--   A window singles out part of a padded answer. Reindexing the input constraints onto these windows describes the same linear checks in the larger answer layout.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Tailored/Intro/SourceCons.lean
--   Companion modules in the same revision include MIPRE.Tailored.Intro.Forms.

import Definitions.hex_13.hex_38.Def_NCTSof03

/- MIPRE.Tailored.Intro.Forms -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# Linear forms on windows of the answers

The linear-constraints processor of the tailored question reduction writes its constraints as
linear forms on fixed windows of the two answers: a register sits at a known offset of the
re-encoded answer (`MIPRE.Tailored.Intro.enc`). This file is the arithmetic of that:

* `dotL c v`, the `F₂` inner product of two bit strings, and `satisfies_append_iff`: the
  constraint `α ++ β ++ [γ]` holds of `a ++ b ++ [true]` exactly when `⟨α, a⟩ + ⟨β, b⟩ = γ`;
* `place n off w`, the vector of length `n` carrying `w` at offset `off`, and `dotL_place`: its
  inner product with `a` is that of `w` with the window of `a` at `off`;
* `eqCons`: the constraints that a window of `a` equals a window of `b`, bit by bit, and
  `eqCons_iff`;
* `guardCons b`: no constraint when the readable condition `b` holds, the rejecting one otherwise.
-/

namespace MIPRE.Tailored.Intro

open Cost

/-! ## The inner product -/

/-- The `F₂` inner product of two bit strings, on their common prefix. -/
def dotL : BitStr → BitStr → Bool
  | x :: c, y :: v => xor (x && y) (dotL c v)
  | _, _ => false

@[simp] theorem dotL_nil_left (v : BitStr) : dotL [] v = false := by cases v <;> rfl

@[simp] theorem dotL_cons_cons (x y : Bool) (c v : BitStr) :
    dotL (x :: c) (y :: v) = xor (x && y) (dotL c v) := rfl

theorem dotL_eq_odd : ∀ c v : BitStr,
    dotL c v = decide (Odd ((List.zipWith (· && ·) c v).count true))
  | [], v => by simp
  | x :: c, [] => by simp [dotL]
  | x :: c, y :: v => by
    rw [dotL_cons_cons, dotL_eq_odd c v, List.zipWith_cons_cons, List.count_cons]
    generalize List.count true (List.zipWith (fun x1 x2 => x1 && x2) c v) = n
    simp only [Nat.odd_iff]
    cases x <;> cases y <;> by_cases h : n % 2 = 1 <;> simp [h, Nat.add_mod]
    all_goals omega

theorem satisfies_iff_dotL {c v : BitStr} (h : c.length = v.length) :
    Satisfies c v ↔ dotL c v = false := by
  simp [Satisfies, dotL_eq_odd, h, Nat.not_odd_iff_even]

theorem dotL_append : ∀ {c c' v v' : BitStr}, c.length = v.length →
    dotL (c ++ c') (v ++ v') = xor (dotL c v) (dotL c' v')
  | [], c', [], v', _ => by simp
  | x :: c, c', y :: v, v', h => by
    simp only [List.cons_append, dotL_cons_cons]
    rw [dotL_append (by simpa using h), Bool.xor_assoc]

/-- **A constraint on the two answers and the affine coordinate**, read. -/
theorem satisfies_append_iff {α β a b : BitStr} (γ : Bool) (ha : α.length = a.length)
    (hb : β.length = b.length) :
    Satisfies (α ++ β ++ [γ]) (a ++ b ++ [true]) ↔ xor (dotL α a) (dotL β b) = γ := by
  rw [satisfies_iff_dotL (by simp [ha, hb]), dotL_append (by simp [ha, hb]),
    dotL_append ha]
  simp only [dotL_cons_cons, Bool.and_true, dotL_nil_left, Bool.xor_false]
  cases γ <;> cases dotL α a <;> cases dotL β b <;> simp

theorem dotL_replicate_false (m : ℕ) (v : BitStr) : dotL (List.replicate m false) v = false := by
  induction m generalizing v with
  | zero => simp
  | succ m ih =>
    cases v with
    | nil => simp [List.replicate_succ, dotL]
    | cons y v => simp [List.replicate_succ, ih]

/-! ## Vectors placed at an offset -/

/-- The vector of length `n` with `w` at offset `off` and zeros elsewhere (when it fits). -/
def place (n off : ℕ) (w : BitStr) : BitStr :=
  List.replicate off false ++ w ++ List.replicate (n - off - w.length) false

theorem length_place {n off : ℕ} {w : BitStr} (h : off + w.length ≤ n) :
    (place n off w).length = n := by
  simp [place]; omega

/-- **The inner product with a placed vector is that with the window.** -/
theorem dotL_place {n off : ℕ} {w a : BitStr} (h : off + w.length ≤ n) (ha : a.length = n) :
    dotL (place n off w) a = dotL w ((a.drop off).take w.length) := by
  unfold place
  conv_lhs => rw [← List.take_append_drop off a]
  rw [List.append_assoc, dotL_append (by simp; omega), dotL_replicate_false, Bool.false_xor]
  conv_lhs => rw [← List.take_append_drop w.length (a.drop off)]
  rw [dotL_append (by simp; omega), dotL_replicate_false, Bool.xor_false]

/-! ## Equality of windows -/

/-- The unit vector `eᵢ` of length `m`. -/
def unit (m i : ℕ) : BitStr := place m i [true]

theorem length_unit {m i : ℕ} (hi : i < m) : (unit m i).length = m :=
  length_place (by simp; omega)

theorem dotL_unit {m i : ℕ} (hi : i < m) {w : BitStr} (hw : w.length = m) :
    dotL (unit m i) w = w[i]'(by omega) := by
  rw [unit, dotL_place (by simp; omega) hw]
  rw [show (w.drop i).take [true].length = [w[i]'(by omega)] by
    simp only [List.length_singleton, List.take_one, List.head?_drop,
      List.getElem?_eq_getElem (by omega : i < w.length), Option.toList_some]]
  simp

/-- The constraints `a_{oa+i} = b_{ob+i}` for `i < m`, on answers of lengths `la`, `lb`. -/
def eqCons (la lb oa ob m : ℕ) : List BitStr :=
  (List.range m).map fun i => place la oa (unit m i) ++ place lb ob (unit m i) ++ [false]

/-- **The window equality constraints hold exactly when the windows are equal.** -/
theorem eqCons_iff {la lb oa ob m : ℕ} {a b : BitStr} (ha : a.length = la) (hb : b.length = lb)
    (hoa : oa + m ≤ la) (hob : ob + m ≤ lb) :
    (∀ c ∈ eqCons la lb oa ob m, Satisfies c (a ++ b ++ [true])) ↔
      (a.drop oa).take m = (b.drop ob).take m := by
  have hwa : ((a.drop oa).take m).length = m := by simp; omega
  have hwb : ((b.drop ob).take m).length = m := by simp; omega
  have key : ∀ i (hi : i < m), (Satisfies (place la oa (unit m i) ++ place lb ob (unit m i) ++
      [false]) (a ++ b ++ [true]) ↔
      ((a.drop oa).take m)[i]'(by omega) = ((b.drop ob).take m)[i]'(by omega)) := by
    intro i hi
    have hu := length_unit hi
    rw [satisfies_append_iff false (by rw [length_place (by omega), ha])
      (by rw [length_place (by omega), hb]),
      dotL_place (by omega) ha, dotL_place (by omega) hb, hu,
      dotL_unit hi hwa, dotL_unit hi hwb]
    cases ((a.drop oa).take m)[i]'(by omega) <;> cases ((b.drop ob).take m)[i]'(by omega) <;>
      simp
  constructor
  · intro h
    apply List.ext_getElem (by rw [hwa, hwb])
    intro i h1 h2
    exact (key i (by omega)).1 (h _ (List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩))
  · intro h c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
    exact (key i (List.mem_range.1 hi)).2 (by simp only [h])

/-! ## Readable guards -/

/-- No constraint when the readable condition holds, the rejecting one otherwise. -/
def guardCons (b : Bool) (d : ℕ) : List BitStr := if b then [] else [rejectConstraint d]

theorem guardCons_iff {b : Bool} {d : ℕ} {v : BitStr} :
    (∀ c ∈ guardCons b d, Satisfies c (v ++ [true])) ↔ b = true := by
  unfold guardCons
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton, forall_eq, iff_false]
    have := not_satisfies_rejectConstraint d v
    exact this
  · simp

end MIPRE.Tailored.Intro

end

/- MIPRE.Tailored.Intro.SourceCons -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The input's constraints, re-indexed into the padded layout

At the edge `(introspect false, introspect true)` the introspection verifier runs the input's
decider on the two input answers carried by the two Introspect answers. For a tailored input,
that decider accepts exactly when the input's constraints hold of the two input answers
(`MIPRE.Tailored.TailoredVerifier.tgame_accepts_iff`). In the padded layout
(`MIPRE.Tailored.Intro.enc`) an Introspect answer carries the input's readable bits at offset `Q`
and its linear bits at offset `Q + R`, so an input constraint becomes a constraint on the two
tailored answers placed in two windows of each (`reindex`), and it holds exactly when the
original holds of the input answers read off those windows (`satisfies_reindex_iff`).
-/

namespace MIPRE.Tailored.Intro

open Cost

/-- Two vectors placed at two offsets of a vector of length `n`, the first before the second. -/
def place2 (n o₁ : ℕ) (w₁ : BitStr) (o₂ : ℕ) (w₂ : BitStr) : BitStr :=
  List.replicate o₁ false ++ w₁ ++ place (n - o₁ - w₁.length) (o₂ - o₁ - w₁.length) w₂

theorem length_place2 {n o₁ o₂ : ℕ} {w₁ w₂ : BitStr} (h₁ : o₁ + w₁.length ≤ o₂)
    (h₂ : o₂ + w₂.length ≤ n) : (place2 n o₁ w₁ o₂ w₂).length = n := by
  rw [place2, List.length_append, length_place (by omega)]
  simp; omega

theorem dotL_place2 {n o₁ o₂ : ℕ} {w₁ w₂ a : BitStr} (h₁ : o₁ + w₁.length ≤ o₂)
    (h₂ : o₂ + w₂.length ≤ n) (ha : a.length = n) :
    dotL (place2 n o₁ w₁ o₂ w₂) a =
      xor (dotL w₁ ((a.drop o₁).take w₁.length)) (dotL w₂ ((a.drop o₂).take w₂.length)) := by
  unfold place2
  conv_lhs => rw [← List.take_append_drop (o₁ + w₁.length) a]
  rw [dotL_append (by simp; omega)]
  have e₁ : List.replicate o₁ false ++ w₁ = place (o₁ + w₁.length) o₁ w₁ := by
    simp [place]
  rw [e₁, dotL_place (by omega) (by simp; omega),
    dotL_place (by omega) (by simp; omega)]
  simp only [List.drop_drop]
  congr 2
  · rw [List.drop_take, List.take_take]; congr 1; omega
  · congr 2; omega

variable (Q R lRa lLa lRb lLb : ℕ)

/-- The two answer windows of an input answer in the layout: the readable bits at `Q`, the
linear ones at `Q + R`. -/
def inputOf (a : BitStr) (lR lL : ℕ) : BitStr := (a.drop Q).take lR ++ (a.drop (Q + R)).take lL

/-- **An input constraint, re-indexed** onto tailored answers of lengths `la`, `lb`; a
constraint of the wrong length (never satisfied) becomes the rejecting one. -/
def reindex (la lb : ℕ) (c : BitStr) : BitStr :=
  if c.length = lRa + lLa + (lRb + lLb) + 1 then
    place2 la Q (c.take lRa) (Q + R) ((c.drop lRa).take lLa) ++
      place2 lb Q ((c.drop (lRa + lLa)).take lRb) (Q + R)
        ((c.drop (lRa + lLa + lRb)).take lLb) ++ [c.getD (lRa + lLa + (lRb + lLb)) false]
  else rejectConstraint (la + lb)

theorem dotL_split_right {c u v : BitStr} (h : u.length ≤ c.length) :
    dotL c (u ++ v) = xor (dotL (c.take u.length) u) (dotL (c.drop u.length) v) := by
  conv_lhs => rw [← List.take_append_drop u.length c]
  exact dotL_append (by simp; omega)

/-- **The re-indexed constraint holds exactly when the original holds of the input answers.** -/
theorem satisfies_reindex_iff {la lb : ℕ} {a b : BitStr} (ha : a.length = la)
    (hb : b.length = lb) (hRa : lRa ≤ R) (hLa : Q + R + lLa ≤ la) (hRb : lRb ≤ R)
    (hLb : Q + R + lLb ≤ lb) (c : BitStr) :
    Satisfies (reindex Q R lRa lLa lRb lLb la lb c) (a ++ b ++ [true]) ↔
      Satisfies c (inputOf Q R a lRa lLa ++ inputOf Q R b lRb lLb ++ [true]) := by
  have w1 : ((a.drop Q).take lRa).length = lRa := by simp; omega
  have w2 : ((a.drop (Q + R)).take lLa).length = lLa := by simp; omega
  have w3 : ((b.drop Q).take lRb).length = lRb := by simp; omega
  have w4 : ((b.drop (Q + R)).take lLb).length = lLb := by simp; omega
  have hlen : (inputOf Q R a lRa lLa ++ inputOf Q R b lRb lLb ++ [true]).length =
      lRa + lLa + (lRb + lLb) + 1 := by
    simp only [inputOf, List.length_append, w1, w2, w3, w4, List.length_singleton]
  unfold reindex
  split_ifs with hc
  · have hca : (c.take lRa).length = lRa := by simp; omega
    have hcb : ((c.drop lRa).take lLa).length = lLa := by simp; omega
    have hcc : ((c.drop (lRa + lLa)).take lRb).length = lRb := by simp; omega
    have hcd : ((c.drop (lRa + lLa + lRb)).take lLb).length = lLb := by simp; omega
    rw [satisfies_iff_dotL (by
        rw [List.length_append, List.length_append, length_place2 (by omega) (by omega),
          length_place2 (by omega) (by omega)]; simp [ha, hb]; omega),
      satisfies_iff_dotL (by rw [hlen, hc]),
      dotL_append (by rw [List.length_append, length_place2 (by omega) (by omega),
        length_place2 (by omega) (by omega)]; simp [ha, hb]),
      dotL_append (by rw [length_place2 (by omega) (by omega), ha]),
      dotL_place2 (by omega) (by omega) ha, dotL_place2 (by omega) (by omega) hb,
      hca, hcb, hcc, hcd]
    simp only [inputOf, List.append_assoc]
    rw [dotL_split_right (u := (a.drop Q).take lRa) (by rw [w1]; omega), w1,
      dotL_split_right (u := (a.drop (Q + R)).take lLa) (by rw [w2]; simp; omega), w2,
      dotL_split_right (u := (b.drop Q).take lRb) (by rw [w3]; simp; omega), w3,
      dotL_split_right (u := (b.drop (Q + R)).take lLb) (by rw [w4]; simp; omega), w4]
    simp only [List.drop_drop]
    have hlast : c.drop (lRa + lLa + lRb + lLb) = [c.getD (lRa + lLa + (lRb + lLb)) false] := by
      apply List.ext_getElem (by simp; omega)
      intro i h1 h2
      simp only [List.length_singleton] at h2
      have hi : i = 0 := by omega
      subst hi
      simp only [List.getElem_drop, List.getElem_singleton, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (show lRa + lLa + (lRb + lLb) < c.length by omega),
        Option.getD_some]
      congr 1; omega
    rw [hlast]
    simp only [Bool.xor_assoc]
  · constructor
    · intro h
      exact absurd h (not_satisfies_rejectConstraint (la + lb) (a ++ b))
    · rintro ⟨hl, -⟩
      exact absurd (hl.trans hlen) hc

end MIPRE.Tailored.Intro

end


