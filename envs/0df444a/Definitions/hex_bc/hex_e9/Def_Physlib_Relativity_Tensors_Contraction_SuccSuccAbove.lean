-- Prove2me | Definitions.hex_bc.hex_e9.Def_Physlib_Relativity_Tensors_Contraction_SuccSuccAbove
-- name    : Physlib_Relativity_Tensors_Contraction_SuccSuccAbove
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T04:19:15.281576+00:00
-- url     : https://prove2.me/theorems/bce967ed-1751-4a8a-b3bb-9a994c95f091
-- title:
--   Finite index deletion and insertion
-- statement:
--   Maps between finite index sets before and after removing two distinct positions, with the inverse and ordering identities needed for tensor contraction.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/Relativity/Tensors/Contraction/SuccSuccAbove.lean#L1-L445

import Mathlib.Data.Finset.Sort

/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/

/-!

# Defining succSuccAbove

In Mathlib there is the `Fin.succAbove` function which gives an embedding of `Fin n` into
`Fin (n + 1)` by leaving a hole at a specified index. We will need a version of this which
gives an embedding of `Fin n` into `Fin (n + 1 + 1)` by leaving holes at
two specified indices. We call this `succSuccAbove`.

We will also need an explicit inverse of this map from
`Fin (n + 1 + 1)` to `Fin n` which is defined on the complement of the two specified indices.
This is similar to `Fin.predAbove` (although not exactly the same),
for this reason we call it `predPredAbove`.

## Implementation

In previous versions of Physlib the function which is now called `succSuccAbove`
was previously called `dropPairEmb` and the function which is now called `predPredAbove` was
previously called `dropPairEmbPre`.

-/

@[expose] public section

namespace Fin

variable {C : Sort*} {n : ℕ} {c : Fin (n + 1 + 1) → C}

/-!

## Defining succSuccAbove

-/

/-!
The definition below is deliberately explicit. Later lemmas identify it with
`Finset.orderEmbOfFin` and `Finset.orderIsoOfFin`, giving a bridge to the Mathlib
API while keeping this form convenient for computation and goals solved by
`decide`.
-/

/-- The embedding of `Fin n` into `Fin (n + 1 + 1)` which leaves a hole
  at `i` and `j`. -/
def succSuccAbove (i j : Fin (n + 1 + 1)) (m : Fin n) : Fin (n + 1 + 1) :=
  if m.1 < i.1 ∧ m.1 < j.1 then
    ⟨m, by omega⟩
  else if m.1 + 1 < i.1 ∧ j.1 ≤ m.1 then
    ⟨m + 1, by omega⟩
  else if i.1 ≤ m.1 ∧ m.1 + 1 < j.1 then
    ⟨m + 1, by omega⟩
  else
    ⟨m + 2, by omega⟩

lemma succSuccAbove_val (i j : Fin (n + 1 + 1)) (m : Fin n) :
    (succSuccAbove i j m).val = if m.1 < i.1 ∧ m.1 < j.1 then m.1
    else if m.1 + 1 < i.1 ∧ j.1 ≤ m.1 then m.1 + 1
    else if i.1 ≤ m.1 ∧ m.1 + 1 < j.1 then m.1 + 1
    else m.1 + 2 := by
  simp only [succSuccAbove]
  grind

lemma succSuccAbove_eq_succAbove_succAbove (i : Fin (n + 1 + 1)) (j : Fin (n + 1)) :
    succSuccAbove i (i.succAbove j) = i.succAbove ∘ j.succAbove := by
  ext m
  simp only [succSuccAbove, succAbove, lt_def, val_castSucc, Function.comp_apply]
  grind

lemma succSuccAbove_injective {n : ℕ}
    (i j : Fin (n + 1 + 1)) : Function.Injective (succSuccAbove i j) := by
  intro a b
  simp only [Fin.ext_iff, succSuccAbove_val]
  grind (splits := 20)

@[simp]
lemma succSuccAbove_eq_iff_eq {n : ℕ}
    (i j : Fin (n + 1 + 1)) (m1 m2 : Fin n) :
    succSuccAbove i j m1 = succSuccAbove i j m2 ↔ m1 = m2 := by
  rw [(succSuccAbove_injective i j).eq_iff]

@[simp]
lemma succSuccAbove_leq_iff_leq {n : ℕ}
    (i j : Fin (n + 1 + 1)) (m1 m2 : Fin n) :
    succSuccAbove i j m1 ≤ succSuccAbove i j m2 ↔ m1 ≤ m2 := by
  simp only [Fin.le_def, Fin.succSuccAbove_val]
  grind (splits := 20)

@[simp]
lemma succSuccAbove_monotone {n : ℕ} (i j : Fin (n + 1 + 1)) :
    Monotone (succSuccAbove i j) := by
  intro a b
  simp

lemma succSuccAbove_strictMono {n : ℕ} (i j : Fin (n + 1 + 1)) :
    StrictMono (succSuccAbove i j) :=
  (succSuccAbove_monotone i j).strictMono_of_injective (succSuccAbove_injective i j)

@[simp]
lemma succSuccAbove_range {i j : Fin (n + 1 + 1)} (hij : i ≠ j) :
    Set.range (succSuccAbove i j) = {i, j}ᶜ := by
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨j, rfl⟩
  · simp_all
  rw [succSuccAbove_eq_succAbove_succAbove, Set.range_comp, Fin.range_succAbove]
  ext a
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_image]
  apply Iff.intro
  · intro h
    obtain ⟨b, h1, rfl⟩ := h
    simpa using h1
  · intro h
    simp at h
    rcases Fin.eq_self_or_eq_succAbove i a with rfl | ⟨a, rfl⟩
    · simp_all
    use a
    simp_all

lemma succSuccAbove_eq_orderEmbOfFin {n : ℕ}
    (i j : Fin (n + 1 + 1)) (hij : i ≠ j) :
    succSuccAbove i j = Finset.orderEmbOfFin {i, j}ᶜ
    (by rw [Finset.card_compl]; simp [Finset.card_pair hij]) := by
  apply ((succSuccAbove_strictMono i j).range_inj
    (OrderEmbedding.strictMono _)).mp
  simp only [succSuccAbove_range hij, Finset.range_orderEmbOfFin, Finset.coe_compl,
      Finset.coe_insert, Finset.coe_singleton]

lemma succSuccAbove_symm (i j : Fin (n + 1 + 1)) :
    succSuccAbove i j = succSuccAbove j i := by
  ext m
  simp only [succSuccAbove_val]
  grind (splits := 5)

set_option warning.simp.varHead false in
@[simp]
lemma apply_succSuccAbove_symm {c : Fin (n + 1 + 1) → C} (i j : Fin (n + 1 + 1))
    (k : Fin n) : c (succSuccAbove i j k) = c (succSuccAbove j i k) := by
  rw [succSuccAbove_symm]

@[simp]
lemma fst_ne_succSuccAbove_pre (i j : Fin (n + 1 + 1)) (m : Fin n) :
    ¬ i = succSuccAbove i j m := by
  simp only [Fin.ext_iff, succSuccAbove_val]
  grind (splits := 5)

@[simp]
lemma succSuccAbove_ne_fst (i j : Fin (n + 1 + 1)) (m : Fin n) :
    ¬ succSuccAbove i j m = i := by
  simp only [Fin.ext_iff, succSuccAbove_val]
  grind (splits := 5)

@[simp]
lemma snd_ne_succSuccAbove_pre (i j : Fin (n + 1 + 1)) (m : Fin n) :
    ¬ j = (succSuccAbove i j) m := by
  rw [succSuccAbove_symm]
  exact fst_ne_succSuccAbove_pre j i m

@[simp]
lemma succSuccAbove_ne_snd (i j : Fin (n + 1 + 1)) (m : Fin n) :
    ¬ succSuccAbove i j m = j := by
  apply Ne.symm
  simp

lemma eq_or_exists_succSuccAbove(i j : Fin (n + 1 + 1)) (hij : i ≠ j) (m : Fin (n + 1 + 1)) :
    m = i ∨ m = j ∨ ∃ m', m = succSuccAbove i j m' := by
  by_cases h : m = i
  · simp [h]
  · by_cases h' : m = j
    · simp [h']
    · obtain ⟨m', rfl⟩ : ∃ y, succSuccAbove i j y = m := by
        simp_all [← Set.mem_range, succSuccAbove_eq_orderEmbOfFin]
      simp

/-!

## predPredAbove

-/

/-- The preimage of `m` under `succSuccAbove i j hij` given that `m` is not equal
  to `i` or `j`. -/
def predPredAbove (i j : Fin (n + 1 + 1)) (hij : i ≠ j) (m : Fin (n + 1 + 1))
    (hm : m ≠ i ∧ m ≠ j) : Fin n :=
  if h1 : m.1 < i.1 ∧ m.1 < j.1 then
      ⟨m, by grind⟩
    else if h2 : m.1 - 1 < i.1 ∧ j.1 ≤ m.1 then
      ⟨m - 1, by grind⟩
    else if h3 : i.1 - 1 ≤ m.1 ∧ m.1 < j.1 then
      ⟨m - 1, by grind⟩
    else
      ⟨m - 2, by grind⟩

@[simp]
lemma succSuccAbove_predPredAbove (i j : Fin (n + 1 + 1)) (hij : i ≠ j) (m : Fin (n + 1 + 1))
    (hm : m ≠ i ∧ m ≠ j) :
    succSuccAbove i j (predPredAbove i j hij m hm) = m := by
  dsimp [succSuccAbove, predPredAbove]
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega

@[simp]
lemma predPredAbove_succSuccAbove (i j : Fin (n + 1 + 1)) (hij : i ≠ j)
    (m : Fin n) :
    predPredAbove i j hij (succSuccAbove i j m) (by simp) = m := by
  apply succSuccAbove_injective i j
  simp

end Fin


