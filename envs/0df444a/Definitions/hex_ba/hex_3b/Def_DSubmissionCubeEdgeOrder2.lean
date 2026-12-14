-- Prove2me | Definitions.hex_ba.hex_3b.Def_DSubmissionCubeEdgeOrder2
-- name    : DSubmissionCubeEdgeOrder2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:20:33.627576+00:00
-- url     : https://prove2.me/theorems/ba3b8174-f175-5f5f-bb07-2edf4f5d41cf
-- title:
--   D module Submission.Cube.EdgeOrder
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Combinatorics.Colex
import Mathlib.Order.Interval.Finset.Fin

/-!
# Prefix-height edge order on the Boolean lattice

Source: `research/adaptive_dft/grouped_edge_rise.md`, section
"Prefix heights give a unique rising path".

Symbols are `Fin m`, vertices are `Finset (Fin m)`.  An *upward edge* is a pair
`(Y, i)` with `i ∉ Y`; it goes from `Y` to `insert i Y`.  Its key is the
lexicographic tuple

`upKey Y i = (h(Y,i), p_i, i, mask Y)`,  `h(Y,i) = 2|Y ∩ [0,i)| - i - |Y|`,
`p_i = i mod 2`, `mask Y = ∑_{y ∈ Y} 2^y`.

A saturated upward chain `Y = Y₀ ⊂ Y₁ ⊂ ⋯ ⊂ Y_r = X` is encoded by the list of added
symbols `[i₁, …, i_r]` (`IsUpPath Y l`, `upEnd Y l = X`); its edge keys are
`upKeys Y l`.  Main results:

* `Cube.exists_unique_rising_upPath`: for `Y ⊆ X` there is exactly one saturated chain
  from `Y` up to `X` whose edge keys are strictly increasing.
* `Cube.exists_unique_rising_downPath`: the downward version. A downward edge `(X, j)`
  with `j ∈ X` goes from `X` to `X.erase j`; it is the reverse of the upward edge
  `(X.erase j, j)`, and the downward order is the reverse order: `downKey X j` is
  `upKey (X.erase j) j` read in the order dual.  For `Y ⊆ X` there is exactly one
  saturated chain from `X` down to `Y` with strictly increasing downward keys.

The proof follows the note: with `K_i(Y) = |Y ∩ [0,i)| - ⌊i/2⌋`, consecutive edges
of a path rise iff the integer `K` strictly increases (`upKey_lt_iff_kKey_lt`); the
greedy choice "smallest index among the minimisers of `K`" gives existence, and a
skipped smaller (or equal, earlier) key blocks every rising completion.
-/

namespace Cube

open Finset

variable {m : ℕ}

/-! ## Labels -/

/-- `|Y ∩ [0,i)|`. -/
def below (Y : Finset (Fin m)) (i : ℕ) : ℕ := (Y.filter (fun y : Fin m => (y : ℕ) < i)).card

/-- Primary label `h(Y,i) = 2|Y ∩ [0,i)| - i - |Y|`. -/
def hKey (Y : Finset (Fin m)) (i : Fin m) : ℤ := 2 * (below Y i : ℤ) - (i : ℕ) - Y.card

/-- Secondary label `p_i = i mod 2`. -/
def pKey (i : Fin m) : ℕ := (i : ℕ) % 2

/-- Binary mask of a subset. -/
def mask (Y : Finset (Fin m)) : ℕ := ∑ y ∈ Y, 2 ^ (y : ℕ)

/-- The key type: lexicographic order on `(h, p, i, mask)`. -/
abbrev Key : Type := ℤ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ

/-- Key of the upward edge `(Y, i)`. -/
def upKey (Y : Finset (Fin m)) (i : Fin m) : Key :=
  toLex (hKey Y i, toLex (pKey i, toLex ((i : ℕ), mask Y)))

/-- The integer `K_i(Y) = |Y ∩ [0,i)| - ⌊i/2⌋` of the note. -/
def kKey (Y : Finset (Fin m)) (i : Fin m) : ℤ := (below Y i : ℤ) - ((i : ℕ) / 2 : ℕ)

lemma mask_injective : Function.Injective (mask : Finset (Fin m) → ℕ) := by
  intro Y Y' h
  have h' : ∑ k ∈ Y.map Fin.valEmbedding, 2 ^ k = ∑ k ∈ Y'.map Fin.valEmbedding, 2 ^ k := by
    simpa [Finset.sum_map, mask] using h
  exact Finset.map_injective Fin.valEmbedding (Finset.geomSum_injective le_rfl h')

lemma upKey_injective : Function.Injective (fun e : Finset (Fin m) × Fin m => upKey e.1 e.2) := by
  rintro ⟨Y, i⟩ ⟨Y', i'⟩ h
  simp only [upKey, toLex_inj, Prod.mk.injEq] at h
  obtain ⟨-, -, hi, hY⟩ := h
  rw [mask_injective hY, Fin.ext hi]

/-! ## Behaviour of `below` under insertion -/

lemma below_insert_of_lt {Y : Finset (Fin m)} {i : Fin m} {j : ℕ} (hi : i ∉ Y)
    (h : (i : ℕ) < j) : below (insert i Y) j = below Y j + 1 := by
  unfold below
  rw [Finset.filter_insert, if_pos h, Finset.card_insert_of_notMem]
  simp [hi]

lemma below_insert_of_le {Y : Finset (Fin m)} {i : Fin m} {j : ℕ} (h : j ≤ (i : ℕ)) :
    below (insert i Y) j = below Y j := by
  unfold below
  rw [Finset.filter_insert, if_neg (show ¬ (i : ℕ) < j by omega)]

lemma below_insert_le (Y : Finset (Fin m)) (i : Fin m) (j : ℕ) :
    below (insert i Y) j ≤ below Y j + 1 := by
  unfold below
  rw [Finset.filter_insert]
  split_ifs
  · exact Finset.card_insert_le _ _
  · omega

lemma below_le (Y : Finset (Fin m)) (j : ℕ) : below Y j ≤ Y.card :=
  Finset.card_filter_le _ _

/-! ## Paths -/

/-- Endpoint of the upward path from `Y` adding the symbols of `l` in order. -/
def upEnd : Finset (Fin m) → List (Fin m) → Finset (Fin m)
  | Y, [] => Y
  | Y, i :: l => upEnd (insert i Y) l

/-- `l` is a saturated upward chain from `Y`: each added symbol is new. -/
def IsUpPath : Finset (Fin m) → List (Fin m) → Prop
  | _, [] => True
  | Y, i :: l => i ∉ Y ∧ IsUpPath (insert i Y) l

/-- Edge keys along the upward path. -/
def upKeys : Finset (Fin m) → List (Fin m) → List Key
  | _, [] => []
  | Y, i :: l => upKey Y i :: upKeys (insert i Y) l

/-- The integers `K` along the upward path. -/
def kKeys : Finset (Fin m) → List (Fin m) → List ℤ
  | _, [] => []
  | Y, i :: l => kKey Y i :: kKeys (insert i Y) l

@[simp] lemma upEnd_nil (Y : Finset (Fin m)) : upEnd Y [] = Y := rfl
@[simp] lemma upEnd_cons (Y : Finset (Fin m)) (i : Fin m) (l : List (Fin m)) :
    upEnd Y (i :: l) = upEnd (insert i Y) l := rfl
@[simp] lemma isUpPath_nil (Y : Finset (Fin m)) : IsUpPath Y [] := trivial
@[simp] lemma isUpPath_cons (Y : Finset (Fin m)) (i : Fin m) (l : List (Fin m)) :
    IsUpPath Y (i :: l) ↔ i ∉ Y ∧ IsUpPath (insert i Y) l := Iff.rfl
@[simp] lemma upKeys_nil (Y : Finset (Fin m)) : upKeys Y [] = [] := rfl
@[simp] lemma upKeys_cons (Y : Finset (Fin m)) (i : Fin m) (l : List (Fin m)) :
    upKeys Y (i :: l) = upKey Y i :: upKeys (insert i Y) l := rfl
@[simp] lemma kKeys_nil (Y : Finset (Fin m)) : kKeys Y [] = [] := rfl
@[simp] lemma kKeys_cons (Y : Finset (Fin m)) (i : Fin m) (l : List (Fin m)) :
    kKeys Y (i :: l) = kKey Y i :: kKeys (insert i Y) l := rfl

lemma upEnd_eq_union (Y : Finset (Fin m)) (l : List (Fin m)) :
    upEnd Y l = Y ∪ l.toFinset := by
  induction l generalizing Y with
  | nil => simp
  | cons i l ih =>
    rw [upEnd_cons, ih]
    ext x; simp only [mem_union, mem_insert, List.toFinset_cons]; tauto

lemma IsUpPath.not_mem {Y : Finset (Fin m)} {l : List (Fin m)} (h : IsUpPath Y l) {j : Fin m}
    (hj : j ∈ l) : j ∉ Y := by
  induction l generalizing Y with
  | nil => simp at hj
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := h
    rcases List.mem_cons.1 hj with rfl | hj
    · exact hi
    · exact fun hY => ih hl hj (mem_insert_of_mem hY)

lemma IsUpPath.nodup {Y : Finset (Fin m)} {l : List (Fin m)} (h : IsUpPath Y l) : l.Nodup := by
  induction l generalizing Y with
  | nil => simp
  | cons i l ih =>
    obtain ⟨_, hl⟩ := h
    exact List.nodup_cons.2 ⟨fun hi => hl.not_mem hi (mem_insert_self _ _), ih hl⟩

lemma isUpPath_iff (Y : Finset (Fin m)) (l : List (Fin m)) :
    IsUpPath Y l ↔ l.Nodup ∧ ∀ j ∈ l, j ∉ Y := by
  induction l generalizing Y with
  | nil => simp
  | cons i l ih =>
    rw [isUpPath_cons, ih, List.nodup_cons]
    simp only [List.mem_cons, forall_eq_or_imp, mem_insert, not_or]
    constructor
    · rintro ⟨hi, hn, hl⟩
      exact ⟨⟨fun h => (hl i h).1 rfl, hn⟩, hi, fun j hj => (hl j hj).2⟩
    · rintro ⟨⟨hi, hn⟩, hY, hl⟩
      exact ⟨hY, hn, fun j hj => ⟨fun h => hi (h ▸ hj), hl j hj⟩⟩

lemma subset_upEnd (Y : Finset (Fin m)) (l : List (Fin m)) : Y ⊆ upEnd Y l := by
  rw [upEnd_eq_union]; exact subset_union_left

/-! ## Comparing consecutive keys -/

/-- Along a path, two consecutive edges rise iff the integer `K` strictly increases.
The `(h, p)` labels of consecutive edges never tie, so the last two keys are
irrelevant. -/
lemma upKey_lt_iff_kKey_lt {Y : Finset (Fin m)} {i i' : Fin m} (hi : i ∉ Y)
    (hi' : i' ∉ insert i Y) :
    upKey Y i < upKey (insert i Y) i' ↔ kKey Y i < kKey (insert i Y) i' := by
  have hne : i' ≠ i := fun h => hi' (h ▸ mem_insert_self _ _)
  have hcard : (insert i Y).card = Y.card + 1 := card_insert_of_notMem hi
  have hb : (below (insert i Y) i' : ℤ) = below Y i' + if (i : ℕ) < i' then 1 else 0 := by
    split_ifs with h
    · rw [below_insert_of_lt hi h]; simp
    · rw [below_insert_of_le (by omega)]; simp
  have hval : (i : ℕ) ≠ i' := fun h => hne (Fin.ext h).symm
  simp only [upKey, kKey, hKey, pKey, Prod.Lex.toLex_lt_toLex, hcard]
  generalize below Y i = c at *
  generalize below (insert i Y) i' = c' at *
  generalize (i : ℕ) = a at *
  generalize (i' : ℕ) = a' at *
  push_cast
  split_ifs at hb with h <;>
  · constructor
    · rintro (h1 | ⟨h1, h2 | ⟨h2, -⟩⟩) <;> omega
    · intro h1; omega

/-- Along an upward path, the edge keys rise (as a chain) iff the `K` values rise. -/
lemma isChain_upKeys_iff {Y : Finset (Fin m)} {l : List (Fin m)} (h : IsUpPath Y l) :
    (upKeys Y l).IsChain (· < ·) ↔ (kKeys Y l).IsChain (· < ·) := by
  induction l generalizing Y with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := h
    cases l with
    | nil => simp
    | cons i' l =>
      obtain ⟨hi', hl'⟩ := hl
      have ih' := ih (Y := insert i Y) ⟨hi', hl'⟩
      simp only [upKeys_cons, kKeys_cons, List.isChain_cons_cons] at ih' ⊢
      rw [upKey_lt_iff_kKey_lt hi hi', ih']

/-! ## The combinatorial core in terms of `K` -/

lemma kKey_insert_le (Y : Finset (Fin m)) (i j : Fin m) :
    kKey (insert i Y) j ≤ kKey Y j + 1 := by
  have := below_insert_le Y i j
  unfold kKey; omega

/-- A pending symbol whose key is at most the last chosen key blocks every rising
completion. -/
lemma blocked {l : List (Fin m)} {Y : Finset (Fin m)} {b : ℤ} {j : Fin m} (hj : j ∈ l)
    (hjb : kKey Y j ≤ b) (hc : (b :: kKeys Y l).IsChain (· < ·)) : False := by
  induction l generalizing Y b with
  | nil => simp at hj
  | cons i l ih =>
    rw [kKeys_cons, List.isChain_cons_cons] at hc
    obtain ⟨hbi, hc⟩ := hc
    rcases List.mem_cons.1 hj with rfl | hj
    · omega
    · exact ih hj (by have := kKey_insert_le Y i j; omega) hc

/-- The greedy rule: `i` minimises `(K, index)` lexicographically over the pending set. -/
def IsGreedy (Y P : Finset (Fin m)) (i : Fin m) : Prop :=
  i ∈ P ∧ ∀ j ∈ P, j ≠ i → kKey Y i < kKey Y j ∨ (kKey Y i = kKey Y j ∧ (i : ℕ) < j)

lemma IsGreedy.unique {Y P : Finset (Fin m)} {i i' : Fin m} (h : IsGreedy Y P i)
    (h' : IsGreedy Y P i') : i = i' := by
  by_contra hne
  have h1 := h.2 i' h'.1 (Ne.symm hne)
  have h2 := h'.2 i h.1 hne
  omega

/-- The first step of a rising path is the greedy one. -/
lemma isGreedy_head {Y : Finset (Fin m)} {i : Fin m} {l : List (Fin m)}
    (hp : IsUpPath Y (i :: l)) (hc : (kKeys Y (i :: l)).IsChain (· < ·)) :
    IsGreedy Y (upEnd Y (i :: l) \ Y) i := by
  obtain ⟨hi, hl⟩ := hp
  refine ⟨?_, ?_⟩
  · rw [upEnd_eq_union]; simp [hi]
  intro j hj hji
  have hjl : j ∈ l := by
    rw [upEnd_eq_union] at hj; simp at hj; tauto
  by_contra hcon
  have hle : kKey (insert i Y) j ≤ kKey Y i := by
    rcases lt_or_ge (kKey Y j) (kKey Y i) with h | h
    · have := kKey_insert_le Y i j; omega
    · have hji' : (j : ℕ) < i := by
        have : (j : ℕ) ≠ i := fun h => hji (Fin.ext h)
        omega
      have heq : kKey Y j = kKey Y i := by omega
      unfold kKey at heq ⊢
      rw [below_insert_of_le hji'.le]; omega
  rw [kKeys_cons] at hc
  exact blocked hjl hle hc

/-- Uniqueness of rising upward paths (in terms of `K`). -/
lemma rising_unique {Y : Finset (Fin m)} {l l' : List (Fin m)} (hp : IsUpPath Y l)
    (hp' : IsUpPath Y l') (he : upEnd Y l = upEnd Y l') (hc : (kKeys Y l).IsChain (· < ·))
    (hc' : (kKeys Y l').IsChain (· < ·)) : l = l' := by
  induction l generalizing Y l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons i' t' =>
      exfalso
      have : i' ∈ upEnd Y (i' :: t') := by rw [upEnd_eq_union]; simp
      rw [← he] at this
      exact hp'.1 this
  | cons i t ih =>
    cases l' with
    | nil =>
      exfalso
      have : i ∈ upEnd Y (i :: t) := by rw [upEnd_eq_union]; simp
      rw [he] at this
      exact hp.1 this
    | cons i' t' =>
      have g := isGreedy_head hp hc
      have g' := isGreedy_head hp' hc'
      rw [he] at g
      obtain rfl := g.unique g'
      rw [ih hp.2 hp'.2 he (List.IsChain.tail hc) (List.IsChain.tail hc')]

/-- Existence of a rising upward path (in terms of `K`) above a lower bound `b`. -/
lemma rising_exists (n : ℕ) : ∀ (Y X : Finset (Fin m)), Y ⊆ X → (X \ Y).card = n →
    ∀ b : ℤ, (∀ j ∈ X \ Y, b < kKey Y j) →
    ∃ l, IsUpPath Y l ∧ upEnd Y l = X ∧ (b :: kKeys Y l).IsChain (· < ·) := by
  induction n with
  | zero =>
    intro Y X hYX hc b _
    refine ⟨[], trivial, ?_, by simp⟩
    rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hc
    exact Subset.antisymm hYX hc
  | succ n ih =>
    intro Y X hYX hc b hb
    have hne : (X \ Y).Nonempty := by rw [← card_pos, hc]; omega
    obtain ⟨i, hiP, hmin⟩ := exists_min_image (X \ Y)
      (fun j => toLex (kKey Y j, (j : ℕ))) hne
    have hiX : i ∈ X := (mem_sdiff.1 hiP).1
    have hiY : i ∉ Y := (mem_sdiff.1 hiP).2
    have hgreedy : ∀ j ∈ X \ Y, j ≠ i →
        kKey Y i < kKey Y j ∨ (kKey Y i = kKey Y j ∧ (i : ℕ) < j) := by
      intro j hj hji
      have := hmin j hj
      rw [Prod.Lex.toLex_le_toLex] at this
      have : (i : ℕ) ≠ j := fun h => hji (Fin.ext h).symm
      omega
    have hsub : insert i Y ⊆ X := insert_subset hiX hYX
    have hcard : (X \ insert i Y).card = n := by
      have : X \ insert i Y = (X \ Y).erase i := by
        ext x; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
      rw [this, card_erase_of_mem hiP, hc]; rfl
    obtain ⟨l, hl, hend, hch⟩ := ih (insert i Y) X hsub hcard (kKey Y i) (by
      intro j hj
      obtain ⟨hjX, hjY⟩ := mem_sdiff.1 hj
      have hji : j ≠ i := fun h => hjY (h ▸ mem_insert_self _ _)
      have hjY' : j ∉ Y := fun h => hjY (mem_insert_of_mem h)
      have hg := hgreedy j (mem_sdiff.2 ⟨hjX, hjY'⟩) hji
      unfold kKey at hg ⊢
      rcases lt_or_ge (i : ℕ) j with h | h
      · rw [below_insert_of_lt hiY h]; push_cast; omega
      · rw [below_insert_of_le h]; omega)
    refine ⟨i :: l, ⟨hiY, hl⟩, hend, ?_⟩
    rw [kKeys_cons, List.isChain_cons_cons]
    exact ⟨hb i hiP, hch⟩

/-! ## Main theorem: unique rising upward path -/

/-- `l` is a saturated upward chain from `Y` to `X` whose edge keys strictly increase. -/
def IsRisingUpPath (Y X : Finset (Fin m)) (l : List (Fin m)) : Prop :=
  IsUpPath Y l ∧ upEnd Y l = X ∧ (upKeys Y l).Pairwise (· < ·)

lemma isRisingUpPath_iff_kKeys {Y X : Finset (Fin m)} {l : List (Fin m)} :
    IsRisingUpPath Y X l ↔ IsUpPath Y l ∧ upEnd Y l = X ∧ (kKeys Y l).IsChain (· < ·) := by
  unfold IsRisingUpPath
  constructor
  · rintro ⟨hp, he, hc⟩
    exact ⟨hp, he, (isChain_upKeys_iff hp).1 (List.isChain_iff_pairwise.2 hc)⟩
  · rintro ⟨hp, he, hc⟩
    exact ⟨hp, he, List.isChain_iff_pairwise.1 ((isChain_upKeys_iff hp).2 hc)⟩

/-- **Unique rising path (upward).** For `Y ⊆ X` there is exactly one saturated chain
`Y = Y₀ ⊂ ⋯ ⊂ Y_r = X` whose edge keys `(h, p, i, mask)` strictly increase. -/
theorem exists_unique_rising_upPath {Y X : Finset (Fin m)} (hYX : Y ⊆ X) :
    ∃! l, IsRisingUpPath Y X l := by
  obtain ⟨l, hp, he, hc⟩ := rising_exists _ Y X hYX rfl (-(m : ℤ)) (by
    intro j _
    have : (j : ℕ) / 2 < m := lt_of_le_of_lt (Nat.div_le_self _ _) j.isLt
    unfold kKey; omega)
  refine ⟨l, isRisingUpPath_iff_kKeys.2 ⟨hp, he, hc.tail⟩, ?_⟩
  intro l' h'
  obtain ⟨hp', he', hc'⟩ := isRisingUpPath_iff_kKeys.1 h'
  exact rising_unique hp' hp (he'.trans he.symm) hc' hc.tail

/-! ## Downward version -/

/-- Key of the downward edge `(X, j)`, `j ∈ X`, from `X` to `X.erase j`: the key of the
reversed upward edge `(X.erase j, j)`, read in the reversed order. -/
def downKey (X : Finset (Fin m)) (j : Fin m) : Keyᵒᵈ := OrderDual.toDual (upKey (X.erase j) j)

/-- Endpoint of the downward path from `X` removing the symbols of `l` in order. -/
def downEnd : Finset (Fin m) → List (Fin m) → Finset (Fin m)
  | X, [] => X
  | X, j :: l => downEnd (X.erase j) l

/-- `l` is a saturated downward chain from `X`: each removed symbol is present. -/
def IsDownPath : Finset (Fin m) → List (Fin m) → Prop
  | _, [] => True
  | X, j :: l => j ∈ X ∧ IsDownPath (X.erase j) l

/-- Downward edge keys along the downward path. -/
def downKeys : Finset (Fin m) → List (Fin m) → List Keyᵒᵈ
  | _, [] => []
  | X, j :: l => downKey X j :: downKeys (X.erase j) l

/-- `l` is a saturated downward chain from `X` to `Y` whose downward keys strictly
increase. -/
def IsRisingDownPath (X Y : Finset (Fin m)) (l : List (Fin m)) : Prop :=
  IsDownPath X l ∧ downEnd X l = Y ∧ (downKeys X l).Pairwise (· < ·)

lemma upEnd_append (Y : Finset (Fin m)) (l l' : List (Fin m)) :
    upEnd Y (l ++ l') = upEnd (upEnd Y l) l' := by
  induction l generalizing Y with
  | nil => rfl
  | cons i l ih => exact ih _

lemma isUpPath_append (Y : Finset (Fin m)) (l l' : List (Fin m)) :
    IsUpPath Y (l ++ l') ↔ IsUpPath Y l ∧ IsUpPath (upEnd Y l) l' := by
  induction l generalizing Y with
  | nil => simp
  | cons i l ih => simp only [List.cons_append, isUpPath_cons, ih, upEnd_cons, and_assoc]

lemma upKeys_append (Y : Finset (Fin m)) (l l' : List (Fin m)) :
    upKeys Y (l ++ l') = upKeys Y l ++ upKeys (upEnd Y l) l' := by
  induction l generalizing Y with
  | nil => rfl
  | cons i l ih => simp [ih]

lemma downEnd_append (X : Finset (Fin m)) (l l' : List (Fin m)) :
    downEnd X (l ++ l') = downEnd (downEnd X l) l' := by
  induction l generalizing X with
  | nil => rfl
  | cons i l ih => exact ih _

lemma isDownPath_append (X : Finset (Fin m)) (l l' : List (Fin m)) :
    IsDownPath X (l ++ l') ↔ IsDownPath X l ∧ IsDownPath (downEnd X l) l' := by
  induction l generalizing X with
  | nil => simp [IsDownPath, downEnd]
  | cons i l ih =>
    simp only [List.cons_append, IsDownPath, ih, downEnd, and_assoc]

/-- A downward path read backwards is an upward path, with the reversed key list. -/
lemma IsDownPath.reverse {X : Finset (Fin m)} {l : List (Fin m)} (h : IsDownPath X l) :
    IsUpPath (downEnd X l) l.reverse ∧ upEnd (downEnd X l) l.reverse = X ∧
      downKeys X l = (upKeys (downEnd X l) l.reverse).reverse.map OrderDual.toDual := by
  induction l generalizing X with
  | nil => simp [downEnd, downKeys]
  | cons j t ih =>
    obtain ⟨hj, ht⟩ := h
    obtain ⟨h1, h2, h3⟩ := ih ht
    simp only [downEnd, List.reverse_cons]
    refine ⟨?_, ?_, ?_⟩
    · rw [isUpPath_append, h2]
      exact ⟨h1, by simp⟩
    · rw [upEnd_append, h2]; simp [insert_erase hj]
    · rw [upKeys_append, h2, downKeys, h3]
      simp [downKey]

/-- An upward path read backwards is a downward path. -/
lemma IsUpPath.reverse {Y : Finset (Fin m)} {l : List (Fin m)} (h : IsUpPath Y l) :
    IsDownPath (upEnd Y l) l.reverse ∧ downEnd (upEnd Y l) l.reverse = Y := by
  induction l generalizing Y with
  | nil => simp [downEnd, IsDownPath]
  | cons i t ih =>
    obtain ⟨hi, ht⟩ := h
    obtain ⟨h1, h2⟩ := ih ht
    simp only [upEnd_cons, List.reverse_cons]
    rw [isDownPath_append, downEnd_append, h2]
    refine ⟨⟨h1, ?_⟩, ?_⟩
    · simp [IsDownPath]
    · simp [downEnd, erase_insert hi]

lemma pairwise_toDual_reverse (L : List Key) :
    (L.reverse.map OrderDual.toDual).Pairwise (· < ·) ↔ L.Pairwise (· < ·) := by
  rw [List.pairwise_map, List.pairwise_reverse]
  simp

/-- **Unique rising path (downward).** For `Y ⊆ X` there is exactly one saturated chain
from `X` down to `Y` whose downward edges occur in increasing order of the downward
schedule (the reversed upward order). It is the reverse of the unique rising upward
path. -/
theorem exists_unique_rising_downPath {Y X : Finset (Fin m)} (hYX : Y ⊆ X) :
    ∃! l, IsRisingDownPath X Y l := by
  obtain ⟨l, ⟨hp, he, hc⟩, huniq⟩ := exists_unique_rising_upPath hYX
  have hr := hp.reverse
  rw [he] at hr
  refine ⟨l.reverse, ⟨hr.1, hr.2, ?_⟩, ?_⟩
  · obtain ⟨-, -, hk⟩ := hr.1.reverse
    rw [hk, hr.2, List.reverse_reverse, pairwise_toDual_reverse]
    exact hc
  · rintro l' ⟨hp', he', hc'⟩
    obtain ⟨h1, h2, h3⟩ := hp'.reverse
    rw [he'] at h1 h2 h3
    rw [h3, pairwise_toDual_reverse] at hc'
    rw [← huniq l'.reverse ⟨h1, h2, hc'⟩, List.reverse_reverse]

end Cube


