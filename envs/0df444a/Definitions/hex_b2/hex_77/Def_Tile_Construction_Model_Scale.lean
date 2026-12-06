-- Prove2me | Definitions.hex_b2.hex_77.Def_Tile_Construction_Model_Scale
-- name    : Tile_Construction_Model_Scale
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:09:40.320493+00:00
-- url     : https://prove2.me/theorems/b277a28c-16c0-4773-a9cf-f59cf468e00c
-- title:
--   Tile.Construction.Model.Scale
-- statement:
--   P14 on the R5 candidate platform: the block side `c(n)` in closed form.
--
--   Definition layer of module `Tile.Construction.Model.Scale` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Model/Scale.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Model.Scale

/-- The number of 17-pitch pass rows before LIFT: `R(n) = n + 14` (PFX offset,
SELECT/ALIGN/PACE, nine FUP, FAN and OUT). -/
def passRows (n : ℕ) : ℕ := n + 14

/-- The word length for target size `n` and counter widths `w` (stored
counters) and `wh` (the radius counter):
`L = 1 + 6·(4n² + 5n + 4 + 15(1 + 2w) + wh + 3)`. -/
def wordLength (n w wh : ℕ) : ℕ :=
  1 + 6 * (4 * n ^ 2 + 5 * n + 4 + 15 * (1 + 2 * w) + wh + 3)

/-- The least `u ≥ v` with `u ≡ r (mod 17)` (for `r < 17`); this is Python's
`up(v, r) = v + (r − v) % 17`, written without integer subtraction. -/
def roundUp17 (v r : ℕ) : ℕ := v + (r + 16 * v) % 17

/-- The radius `a = min {u ≥ 32L + 17R + 320 : u ≡ 6 (mod 17)}`. -/
def radius (n w wh : ℕ) : ℕ :=
  roundUp17 (32 * wordLength n w wh + 17 * passRows n + 320) 6

/-- The block side (pitch) `c = min {u ≥ 2a + 210 : u ≡ 0 (mod 17)}`. -/
def pitch (n w wh : ℕ) : ℕ := roundUp17 (2 * radius n w wh + 210) 0

/-- The Q6 height `h = (a − 57)/17`: the number of Q6 continue passes. -/
def height (n w wh : ℕ) : ℕ := (radius n w wh - 57) / 17

/-- `roundUp17 v r` is the least `u ≥ v` in the residue class `r`. -/
theorem roundUp17_spec (v r : ℕ) (hr : r < 17) :
    v ≤ roundUp17 v r ∧ roundUp17 v r < v + 17 ∧ roundUp17 v r % 17 = r := by
  unfold roundUp17; omega

/-- `roundUp17` is monotone. -/
theorem roundUp17_mono {v v' : ℕ} (r : ℕ) (_hr : r < 17) (h : v ≤ v') :
    roundUp17 v r ≤ roundUp17 v' r := by
  unfold roundUp17; omega

/-- The word length is linear in the widths:
`L = (24n² + 30n + 133) + 180w + 6wh`. -/
theorem wordLength_eq (n w wh : ℕ) :
    wordLength n w wh = wordLength n 0 0 + 180 * w + 6 * wh := by
  unfold wordLength; ring

/-- The radius window: `32L + 17R + 320 ≤ a ≤ 32L + 17R + 336`. -/
theorem radius_bounds (n w wh : ℕ) :
    32 * wordLength n w wh + 17 * passRows n + 320 ≤ radius n w wh ∧
    radius n w wh ≤ 32 * wordLength n w wh + 17 * passRows n + 336 := by
  have := roundUp17_spec (32 * wordLength n w wh + 17 * passRows n + 320) 6 (by norm_num)
  unfold radius; omega

/-- **`a = 17h + 57` exactly.** -/
theorem radius_eq (n w wh : ℕ) : radius n w wh = 17 * height n w wh + 57 := by
  have h1 := roundUp17_spec (32 * wordLength n w wh + 17 * passRows n + 320) 6 (by norm_num)
  have h2 := radius_bounds n w wh
  unfold height; unfold radius at *; omega

/-- **`c = 34h + 340` exactly** (the residue rounding adds 16 to `2a + 210`). -/
theorem pitch_eq (n w wh : ℕ) : pitch n w wh = 34 * height n w wh + 340 := by
  have ha := radius_eq n w wh
  unfold pitch roundUp17; rw [ha]; omega

/-- The radius counter clears the pass rows: `h ≥ R + 16` (R5 needs `h > R + 15`
so that every stored counter is a natural number). -/
theorem passRows_add_le_height (n w wh : ℕ) : passRows n + 16 ≤ height n w wh := by
  have ha := radius_eq n w wh
  have hb := radius_bounds n w wh
  have hL : 1 ≤ wordLength n w wh := by unfold wordLength; omega
  omega

/-- **The affine form of the pitch.** `c = 64L + 34R + δ` with
`866 ≤ δ ≤ 898`, hence (as `L ≥ 34n`) `c ≤ 65L + 1374`. -/
theorem pitch_affine (n w wh : ℕ) :
    64 * wordLength n w wh + 34 * passRows n + 866 ≤ pitch n w wh ∧
    pitch n w wh ≤ 64 * wordLength n w wh + 34 * passRows n + 898 ∧
    pitch n w wh ≤ 65 * wordLength n w wh + 1374 := by
  have ha := radius_eq n w wh
  have hc := pitch_eq n w wh
  have hb := radius_bounds n w wh
  have hL : 34 * n ≤ wordLength n w wh := by unfold wordLength; nlinarith
  unfold passRows at *
  omega

/-- Lattice points. -/
abbrev Pt := ℤ × ℤ × ℤ

/-- One quarter turn `(x, y, z) ↦ (y, −x, z)`. -/
def rot1 (p : Pt) : Pt := (p.2.1, -p.1, p.2.2)

/-- Rotation by `j` quarter turns (Python `rot(p, j)`). -/
def rot (p : Pt) (j : ℕ) : Pt := rot1^[j % 4] p

/-- The starting z-band of chain `k` (`84, 63, 42` for `k = 0, 1, 3`). -/
def bandZ : ℕ → ℤ
  | 0 => 84
  | 1 => 63
  | _ => 42

/-- **The margin-17 walker start** `px = −(32L + 17)` of the adopted G1 seam
repair (`G1/RESULT.md:153-180`, `G1/shift_layout.py:7-36`'s
`solve(n, margin=17)`: `ox = px = -32*L-margin`). This replaces the original
`gate1_census.land`'s unrepaired `ox = -32L`, which put the opposing TDN
staircases seven cells deep in an occupied-cell collision
(`G1/seam_review.py`, `G1/RESULT.md` "Opposing TDN staircases"). -/
def px (L : ℤ) : ℤ := -32 * L - 17

/-- The landing cell one level up (the LU sits at `z + 1`). -/
def lift (p : Pt) : Pt := (p.1, p.2.1, p.2.2 + 1)

/-- The chains that carry counters in PROGRAM4. -/
def chains : List ℕ := [0, 1, 3]

/-- **The solved counters** of chain `k` at widths `(w, wh)` (margin-17
route): chain 0 `[2h+1−R, 2]`, chain 1 `[h−R+1, h+4, 2]`,
chain 3 `[h−R+3, 3, 3, h+15, 2]`. -/
def counters (n w wh : ℕ) : ℕ → List ℕ
  | 0 => [2 * height n w wh + 1 - passRows n, 2]
  | 1 => [height n w wh - passRows n + 1, height n w wh + 4, 2]
  | _ => [height n w wh - passRows n + 3, 3, 3, height n w wh + 15, 2]

/-- The largest stored counter over all chains. -/
def maxCounter (n w wh : ℕ) : ℕ :=
  ((chains.map (counters n w wh)).flatten).foldr max 0

/-- The largest counter is chain 0's first one, `2h + 1 − R`. -/
theorem maxCounter_eq (n w wh : ℕ) :
    maxCounter n w wh = 2 * height n w wh + 1 - passRows n := by
  have := passRows_add_le_height n w wh
  simp only [maxCounter, chains, counters, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.cons_append, List.nil_append, List.append_nil, List.foldr_cons,
    List.foldr_nil]
  omega

section Ports

variable (n w wh : ℕ)

/-- The integer parameters of the port equations at widths `(w, wh)`. -/
local notation "Lz" => ((wordLength n w wh : ℕ) : ℤ)

local notation "az" => ((radius n w wh : ℕ) : ℤ)

local notation "cz" => ((pitch n w wh : ℕ) : ℤ)

local notation "Rz" => ((passRows n : ℕ) : ℤ)

local notation "hz" => ((height n w wh : ℕ) : ℤ)

end Ports

/-- Componentwise order on width pairs. -/
def Le2 (p q : ℕ × ℕ) : Prop := p.1 ≤ q.1 ∧ p.2 ≤ q.2

/-- The width map of `gate1_census.fixed`: the bit lengths (at least 1) of the
largest stored counter and of the radius counter `h`. -/
def widthStep (n : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (max 1 (Nat.size (maxCounter n p.1 p.2)), max 1 (Nat.size (height n p.1 p.2)))

/-- The trial width `W(n) = 20 + 2·⌈log₂(n+1)⌉` of R5 §6.2. -/
def trialWidth (n : ℕ) : ℕ := 20 + 2 * Nat.size n

/-- **The widths**: `2W(n)` iterations of the width map from `(1,1)`; by
`widths_fixed` and `widths_least` this is the least fixed pair above `(1,1)`,
i.e. what `gate1_census.fixed` returns. -/
def widths (n : ℕ) : ℕ × ℕ := (widthStep n)^[2 * trialWidth n] (1, 1)

/-- **The R5 word length** `L(n)` at the fixed widths. -/
def wordLengthR5 (n : ℕ) : ℕ := wordLength n (widths n).1 (widths n).2

/-- The R5 radius `a(n)` at the fixed widths. -/
def radiusR5 (n : ℕ) : ℕ := radius n (widths n).1 (widths n).2

/-- The R5 Q6 height `h(n)` at the fixed widths. -/
def heightR5 (n : ℕ) : ℕ := height n (widths n).1 (widths n).2

/-- **The R5 block side `c(n)`** at the fixed widths. -/
def scaleR5 (n : ℕ) : ℕ := pitch n (widths n).1 (widths n).2

theorem height_mono (n : ℕ) {w wh w' wh' : ℕ} (h1 : w ≤ w') (h2 : wh ≤ wh') :
    height n w wh ≤ height n w' wh' := by
  have hL : wordLength n w wh ≤ wordLength n w' wh' := by
    rw [wordLength_eq n w wh, wordLength_eq n w' wh']; omega
  have := roundUp17_mono 6 (by norm_num)
    (show 32 * wordLength n w wh + 17 * passRows n + 320 ≤
      32 * wordLength n w' wh' + 17 * passRows n + 320 by omega)
  unfold height radius; omega

/-- The width map is monotone. -/
theorem widthStep_mono (n : ℕ) {p q : ℕ × ℕ} (h : Le2 p q) :
    Le2 (widthStep n p) (widthStep n q) := by
  have hh := height_mono n h.1 h.2
  have hm : maxCounter n p.1 p.2 ≤ maxCounter n q.1 q.2 := by
    rw [maxCounter_eq, maxCounter_eq]; omega
  exact ⟨max_le_max le_rfl (Nat.size_le_size hm), max_le_max le_rfl (Nat.size_le_size hh)⟩

/-- At the trial widths the pitch is below `2^(W−1)`, for every `n`:
`c(n, W, W) ≤ 275264·t² < 2^19·t²` with `t = 2^{size n} > n`. -/
theorem pitch_trial_lt (n : ℕ) :
    pitch n (trialWidth n) (trialWidth n) < 2 ^ (19 + 2 * Nat.size n) := by
  have hc := (pitch_affine n (trialWidth n) (trialWidth n)).2.1
  set s := Nat.size n with hs
  set t := 2 ^ s with ht
  have hnt : n < t := Nat.lt_size_self n
  have hst : s < t := Nat.lt_two_pow_self
  have ht1 : 1 ≤ t := Nat.one_le_two_pow
  have hL : wordLength n (trialWidth n) (trialWidth n) = 24 * n ^ 2 + 30 * n + 3853 + 372 * s := by
    unfold wordLength trialWidth; rw [← hs]; ring
  have hpow : 2 ^ (19 + 2 * s) = 524288 * (t * t) := by
    rw [ht, show 19 + 2 * s = 19 + (s + s) by ring, pow_add, pow_add]; norm_num
  rw [hpow]
  unfold passRows at hc
  rw [hL] at hc
  nlinarith

/-- The width map sends pairs below `(W, W)` to pairs below `(W, W)`. -/
theorem widthStep_le_trial (n : ℕ) {p : ℕ × ℕ} (h : Le2 p (trialWidth n, trialWidth n)) :
    Le2 (widthStep n p) (trialWidth n, trialWidth n) := by
  have hc := pitch_trial_lt n
  have hp : pitch n p.1 p.2 ≤ pitch n (trialWidth n) (trialWidth n) := by
    have := height_mono n (show p.1 ≤ trialWidth n from h.1) (show p.2 ≤ trialWidth n from h.2)
    rw [pitch_eq, pitch_eq]; omega
  have hmc : maxCounter n p.1 p.2 < pitch n p.1 p.2 := by
    rw [maxCounter_eq, pitch_eq]; omega
  have hhc : height n p.1 p.2 < pitch n p.1 p.2 := by rw [pitch_eq]; omega
  have hW : 19 + 2 * Nat.size n ≤ trialWidth n := by unfold trialWidth; omega
  have key : ∀ v, v < pitch n p.1 p.2 → Nat.size v ≤ trialWidth n := fun v hv =>
    (Nat.size_le.2 (lt_of_lt_of_le (lt_of_lt_of_le hv hp) (lt_of_lt_of_le hc
      (Nat.pow_le_pow_right (by norm_num) hW)).le))
  refine ⟨max_le (by unfold trialWidth; omega) (key _ hmc),
    max_le (by unfold trialWidth; omega) (key _ hhc)⟩

section Iteration

variable (n : ℕ)

/-- The `k`-th width iterate. -/
local notation "X" k => (widthStep n)^[k] (1, 1)

theorem iterate_succ_eq (k : ℕ) : (X (k + 1)) = widthStep n (X k) :=
  Function.iterate_succ_apply' _ _ _

/-- The iterates increase. -/
theorem iterate_le_succ (k : ℕ) : Le2 (X k) (X (k + 1)) := by
  induction k with
  | zero =>
      simp only [Function.iterate_zero, id, zero_add, Function.iterate_one, widthStep]
      exact ⟨le_max_left _ _, le_max_left _ _⟩
  | succ k ih =>
      have := widthStep_mono n ih
      rwa [← iterate_succ_eq, ← iterate_succ_eq] at this

/-- The iterates stay below the trial widths. -/
theorem iterate_le_trial (k : ℕ) : Le2 (X k) (trialWidth n, trialWidth n) := by
  induction k with
  | zero =>
      show Le2 (1, 1) (trialWidth n, trialWidth n)
      exact ⟨by unfold trialWidth; omega, by unfold trialWidth; omega⟩
  | succ k ih => rw [iterate_succ_eq]; exact widthStep_le_trial n ih

/-- Either a repeat has occurred by step `k`, or the width sum has grown by `k`. -/
theorem repeat_or_grow (k : ℕ) :
    (∃ j ≤ k, (X j) = (X (j + 1))) ∨ k + 2 ≤ (X k).1 + (X k).2 := by
  induction k with
  | zero => right; simp
  | succ k ih =>
      rcases ih with ⟨j, hj, e⟩ | hg
      · exact Or.inl ⟨j, by omega, e⟩
      · by_cases e : (X k) = (X (k + 1))
        · exact Or.inl ⟨k, by omega, e⟩
        · right
          have hle := iterate_le_succ n k
          unfold Le2 at hle
          have : (X k).1 ≠ (X (k + 1)).1 ∨ (X k).2 ≠ (X (k + 1)).2 := by
            by_contra hc; push Not at hc; exact e (Prod.ext hc.1 hc.2)
          omega

/-- After a repeat the iterates are constant. -/
theorem iterate_const_of_repeat {j : ℕ} (e : (X j) = (X (j + 1))) :
    ∀ m, j ≤ m → (X m) = (X j) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [iterate_succ_eq, ih, ← iterate_succ_eq, ← e]

end Iteration

/-- **The widths are a fixed pair of the width map.** -/
theorem widths_fixed (n : ℕ) : widthStep n (widths n) = widths n := by
  have hW : 1 ≤ trialWidth n := by unfold trialWidth; omega
  obtain ⟨j, hj, e⟩ : ∃ j ≤ 2 * trialWidth n - 1,
      ((widthStep n)^[j] (1, 1)) = ((widthStep n)^[j + 1] (1, 1)) := by
    rcases repeat_or_grow n (2 * trialWidth n - 1) with h | h
    · exact h
    · have := iterate_le_trial n (2 * trialWidth n - 1)
      exact absurd h (by unfold Le2 at this; omega)
  have h1 := iterate_const_of_repeat n e (2 * trialWidth n) (by omega)
  have h2 := iterate_const_of_repeat n e (2 * trialWidth n + 1) (by omega)
  unfold widths
  rw [← iterate_succ_eq, h1, h2]

/-- **Self-consistency of the widths**: the stored-counter width is exactly the
bit length of the largest solved counter and the radius-counter width that of
`h(n)` (each at least 1). -/
theorem widths_spec (n : ℕ) :
    (widths n).1 = max 1 (Nat.size (maxCounter n (widths n).1 (widths n).2)) ∧
    (widths n).2 = max 1 (Nat.size (heightR5 n)) := by
  have := widths_fixed n
  unfold widthStep at this
  exact ⟨(congrArg Prod.fst this).symm, (congrArg Prod.snd this).symm⟩

/-- **Closed form of the R5 block side.**  At the fixed widths,
`a(n) = 17h(n) + 57`, `c(n) = 34h(n) + 340`, and `c(n) = 64L(n) + 34(n+14) + δ`
with `866 ≤ δ ≤ 898`; in particular `c(n) ≤ 65L(n) + 1374`. -/
theorem scaleR5_closed_form (n : ℕ) :
    radiusR5 n = 17 * heightR5 n + 57 ∧ scaleR5 n = 34 * heightR5 n + 340 ∧
    64 * wordLengthR5 n + 34 * (n + 14) + 866 ≤ scaleR5 n ∧
    scaleR5 n ≤ 64 * wordLengthR5 n + 34 * (n + 14) + 898 ∧
    scaleR5 n ≤ 65 * wordLengthR5 n + 1374 :=
  ⟨radius_eq _ _ _, pitch_eq _ _ _, (pitch_affine _ _ _).1, (pitch_affine _ _ _).2.1,
    (pitch_affine _ _ _).2.2⟩

end Tile.Construction.Model.Scale


