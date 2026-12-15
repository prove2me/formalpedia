-- Prove2me | Definitions.hex_28.hex_3a.Def_NCTSof06
-- name    : NCTSof06
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:07:40.113268+00:00
-- url     : https://prove2.me/theorems/283a0839-54ba-5c9b-91ab-76ab86f14e87
-- title:
--   Soundness and completeness of the subgroup test
-- statement:
--   The estimates transfer high test success to a strategy for the original tailored game. In the other direction a perfect strategy in the prescribed signed permutation model gives a finite action passing the required challenges. The trace identity relates the game measurements to stabilizer probabilities.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Tailored/Sofic/Passes.lean
--   Companion modules in the same revision include MIPRE.Tailored.Sofic.Significance, MIPRE.Tailored.Sofic.Perturb, MIPRE.Tailored.Sofic.Soundness, MIPRE.Tailored.Sofic.ZStrat, MIPRE.Tailored.Sofic.TraceIdentity.

import Definitions.hex_e3.hex_6b.Def_NCTSof05
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_ee.hex_fe.Def_NCTSof04

/- MIPRE.Tailored.Sofic.Significance -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The significance of the generators of the associated test

Proposition I:2283, for `assocTest g`. The words of the challenge at `(x, y)` use only `J` and the
variables `X(x, i)`, `i < ℓ(x)`, and `X(y, i)`, `i < ℓ(y)` (`wordOK_words`); there are at most
`2 + 2(ℓ(x) + ℓ(y)) + ℓ(x)² + ℓ(y)² + 2(ℓ^R(x) + ℓ^R(y)) + 2^{ℓ(x) + ℓ(y) + 1} + 1` of them,
the constraint words being deduplicated, each of length at most `ℓ(x) + ℓ(y) + 4`. Hence, with
`L = Λ = g.ansLen`, every generator has significance at most
`sigBound g = (2L + 4)(3 + 8L + 2L² + 2·4^L)` (`sig_le`), and the variable `X(x, i)` at most
`sigBound g · m(x) / W`, where `m(x) = Σ_y (w(x, y) + w(y, x))` is the weight of the question
pairs at `x` and `W` the total weight (`sig_genX_le`).

The paper's count is finer (`4 · 2^{2Λ}`); the coarser one suffices for the perturbation bound.
-/

namespace MIPRE.Tailored.Sofic

open SubgroupTestValue TailoredGameValue Finset

/-! ## Bit lists -/

theorem length_allBits : ∀ n, (allBits n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    simp [allBits, List.length_flatMap, List.map_const', List.sum_replicate,
      length_allBits n, pow_succ]

theorem mem_allBits : ∀ (n : ℕ) (l : List Bool), l.length = n → l ∈ allBits n
  | 0, l, h => by simp at h; simp [h, allBits]
  | n + 1, [], h => by simp at h
  | n + 1, b :: r, h => by
    simp only [allBits, List.mem_flatMap]
    refine ⟨r, mem_allBits n r (by simpa using h), ?_⟩
    cases b <;> simp

theorem length_consWord_le (g : TailoredGameData) (x y : ℕ) (c : List Bool) :
    (consWord g x y c).length ≤ g.lenAt x + g.lenAt y + 1 := by
  unfold consWord
  split_ifs with h1 h2
  · simp [wJ, wX, genW, List.length_flatMap, List.map_const', List.sum_replicate]
    have := List.length_filter_le (fun i => c.getD i false) (List.range (g.lenAt x))
    have := List.length_filter_le (fun i => c.getD (g.lenAt x + i) false) (List.range (g.lenAt y))
    simp at *
    omega
  · simp [wX, genW, List.length_flatMap, List.map_const', List.sum_replicate]
    have := List.length_filter_le (fun i => c.getD i false) (List.range (g.lenAt x))
    have := List.length_filter_le (fun i => c.getD (g.lenAt x + i) false) (List.range (g.lenAt y))
    simp at *
    omega
  · simp [wJ, genW]

theorem length_consWords_le (g : TailoredGameData) (x y : ℕ) :
    (consWords g x y).length ≤ 2 ^ (g.lenAt x + g.lenAt y + 1) + 1 := by
  unfold consWords
  have hsub : ((consAt g x y).map fun e => consWord g x y e.2.2.2).dedup ⊆
      wJ :: (allBits (g.lenAt x + g.lenAt y + 1)).map (consWord g x y) := by
    intro w hw
    rw [List.mem_dedup, List.mem_map] at hw
    obtain ⟨e, _, rfl⟩ := hw
    by_cases h : e.2.2.2.length = g.lenAt x + g.lenAt y + 1
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (mem_allBits _ _ h))
    · have : consWord g x y e.2.2.2 = wJ := by simp [consWord, h]
      rw [this]; exact List.mem_cons_self
  have := ((List.nodup_dedup _).subperm hsub).length_le
  simpa [length_allBits, add_comm] using this

/-! ## The generators of a challenge -/

/-- The generators that may occur in the challenge at `(x, y)`. -/
def GenOK (g : TailoredGameData) (x y k : ℕ) : Prop :=
  k = genJ ∨ (∃ i < g.lenAt x, k = genX g x i) ∨ (∃ i < g.lenAt y, k = genX g y i)

/-- Every letter of `w` is a generator of the challenge at `(x, y)`. -/
def WordOK (g : TailoredGameData) (x y : ℕ) (w : Word) : Prop := ∀ l ∈ w, GenOK g x y l.1

variable {g : TailoredGameData} {x y : ℕ}

theorem wordOK_append {u v : Word} (hu : WordOK g x y u) (hv : WordOK g x y v) :
    WordOK g x y (u ++ v) := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact hu l h
  · exact hv l h

theorem wordOK_invW {u : Word} (hu : WordOK g x y u) : WordOK g x y (invW u) := by
  intro l hl
  simp only [invW, List.mem_reverse, List.mem_map] at hl
  obtain ⟨l', hl', rfl⟩ := hl
  exact hu l' hl'

theorem wordOK_commW {u v : Word} (hu : WordOK g x y u) (hv : WordOK g x y v) :
    WordOK g x y (commW u v) :=
  wordOK_append (wordOK_append (wordOK_append hu hv) (wordOK_invW hu)) (wordOK_invW hv)

theorem wordOK_wJ : WordOK g x y wJ := by
  intro l hl; simp [wJ, genW] at hl; subst hl; left; rfl

theorem wordOK_nil : WordOK g x y [] := by intro l hl; simp at hl

theorem wordOK_wX_x {i : ℕ} (hi : i < g.lenAt x) : WordOK g x y (wX g x i) := by
  intro l hl; simp [wX, genW] at hl; subst hl; right; left; exact ⟨i, hi, rfl⟩

theorem wordOK_wX_y {i : ℕ} (hi : i < g.lenAt y) : WordOK g x y (wX g y i) := by
  intro l hl; simp [wX, genW] at hl; subst hl; right; right; exact ⟨i, hi, rfl⟩

theorem wordOK_varsAt_x {X : Word} (h : X ∈ varsAt g x) : WordOK g x y X := by
  simp only [varsAt, List.mem_map, List.mem_range] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact wordOK_wX_x hi

theorem wordOK_varsAt_y {X : Word} (h : X ∈ varsAt g y) : WordOK g x y X := by
  simp only [varsAt, List.mem_map, List.mem_range] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact wordOK_wX_y hi

theorem wordOK_flatMap_x (L : List ℕ) (hL : ∀ i ∈ L, i < g.lenAt x) :
    WordOK g x y (L.flatMap (wX g x)) := by
  intro l hl
  obtain ⟨i, hi, hl⟩ := List.mem_flatMap.mp hl
  exact wordOK_wX_x (hL i hi) l hl

theorem wordOK_flatMap_y (L : List ℕ) (hL : ∀ i ∈ L, i < g.lenAt y) :
    WordOK g x y (L.flatMap (wX g y)) := by
  intro l hl
  obtain ⟨i, hi, hl⟩ := List.mem_flatMap.mp hl
  exact wordOK_wX_y (hL i hi) l hl

theorem wordOK_words {w : Word} (hw : w ∈ words g x y) : WordOK g x y w := by
  unfold words at hw
  rcases List.mem_append.mp hw with hw | hw
  · rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨⟨w', b⟩, hwb, rfl⟩ := List.mem_map.mp hw
      unfold fixedLits at hwb
      simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap, Prod.mk.injEq,
        List.not_mem_nil, or_false] at hwb
      rcases hwb with ((((h | h) | ⟨X, hX, rfl, -⟩) | ⟨X, hX, rfl, -⟩) | ⟨X, hX, X', hX', rfl, -⟩) |
        ⟨X, hX, X', hX', rfl, -⟩
      · rw [h.1]; exact wordOK_wJ
      · rw [h.1]; exact wordOK_append wordOK_wJ wordOK_wJ
      · rcases hX with hX | hX
        · exact wordOK_commW wordOK_wJ (wordOK_varsAt_x hX)
        · exact wordOK_commW wordOK_wJ (wordOK_varsAt_y hX)
      · rcases hX with hX | hX
        · exact wordOK_append (wordOK_varsAt_x hX) (wordOK_varsAt_x hX)
        · exact wordOK_append (wordOK_varsAt_y hX) (wordOK_varsAt_y hX)
      · exact wordOK_commW (wordOK_varsAt_x hX) (wordOK_varsAt_x hX')
      · exact wordOK_commW (wordOK_varsAt_y hX) (wordOK_varsAt_y hX')
    · obtain ⟨X, hX, hw⟩ := List.mem_flatMap.mp hw
      have hXok : WordOK g x y X := by
        unfold readVars at hX
        rcases List.mem_append.mp hX with hX | hX
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hX
          exact wordOK_wX_x (lt_of_lt_of_le (List.mem_range.mp hi) (Nat.le_add_right _ _))
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hX
          exact wordOK_wX_y (lt_of_lt_of_le (List.mem_range.mp hi) (Nat.le_add_right _ _))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hXok
      · exact wordOK_append wordOK_wJ hXok
  · unfold consWords at hw
    rw [List.mem_dedup, List.mem_map] at hw
    obtain ⟨e, _, rfl⟩ := hw
    unfold consWord
    split_ifs
    · refine wordOK_append (wordOK_append wordOK_wJ (wordOK_flatMap_x _ ?_)) (wordOK_flatMap_y _ ?_)
      · intro i hi; exact List.mem_range.mp (List.mem_of_mem_filter hi)
      · intro i hi; exact List.mem_range.mp (List.mem_of_mem_filter hi)
    · refine wordOK_append (wordOK_append wordOK_nil (wordOK_flatMap_x _ ?_)) (wordOK_flatMap_y _ ?_)
      · intro i hi; exact List.mem_range.mp (List.mem_of_mem_filter hi)
      · intro i hi; exact List.mem_range.mp (List.mem_of_mem_filter hi)
    · exact wordOK_wJ

/-! ## Lengths -/

private theorem length_varsAt {z : ℕ} {X : Word} (h : X ∈ varsAt g z) : X.length = 1 := by
  simp only [varsAt, List.mem_map, List.mem_range] at h
  obtain ⟨i, _, rfl⟩ := h
  rfl

private theorem length_invW (u : Word) : (invW u).length = u.length := by simp [invW]

private theorem length_commW (u v : Word) :
    (commW u v).length = 2 * u.length + 2 * v.length := by
  simp [commW, length_invW]; ring

theorem length_words_le {w : Word} (hw : w ∈ words g x y) :
    w.length ≤ g.lenAt x + g.lenAt y + 4 := by
  unfold words at hw
  rcases List.mem_append.mp hw with hw | hw
  · rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨⟨w', b⟩, hwb, rfl⟩ := List.mem_map.mp hw
      unfold fixedLits at hwb
      simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap, Prod.mk.injEq,
        List.not_mem_nil, or_false] at hwb
      rcases hwb with ((((h | h) | ⟨X, hX, rfl, -⟩) | ⟨X, hX, rfl, -⟩) | ⟨X, hX, X', hX', rfl, -⟩) |
        ⟨X, hX, X', hX', rfl, -⟩
      · rw [h.1]; simp [wJ, genW]
      · rw [h.1]; simp [wJ, genW]
      · have : X.length = 1 := by
          rcases hX with hX | hX <;> exact length_varsAt hX
        simp [length_commW, this, wJ, genW]
      · have : X.length = 1 := by
          rcases hX with hX | hX <;> exact length_varsAt hX
        simp [this]
      · simp [length_commW, length_varsAt hX, length_varsAt hX']
      · simp [length_commW, length_varsAt hX, length_varsAt hX']
    · obtain ⟨X, hX, hw⟩ := List.mem_flatMap.mp hw
      have hXl : X.length = 1 := by
        unfold readVars at hX
        rcases List.mem_append.mp hX with hX | hX
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hX; rfl
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hX; rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · omega
      · simp [hXl, wJ, genW]
  · unfold consWords at hw
    rw [List.mem_dedup, List.mem_map] at hw
    obtain ⟨e, _, rfl⟩ := hw
    have := length_consWord_le g x y e.2.2.2
    omega

theorem length_fixedLits :
    (fixedLits g x y).length = 2 + 2 * (g.lenAt x + g.lenAt y) + g.lenAt x ^ 2 + g.lenAt y ^ 2 := by
  simp [fixedLits, varsAt, List.length_flatMap, Function.comp_def, List.map_const',
    List.sum_replicate]
  ring

theorem length_readWords : (readWords g x y).length = 2 * (g.lenRAt x + g.lenRAt y) := by
  simp [readWords, readVars, List.length_flatMap, Function.comp_def, List.map_const',
    List.sum_replicate]
  ring

theorem lenRAt_le_lenAt (z : ℕ) : g.lenRAt z ≤ g.lenAt z := Nat.le_add_right _ _

theorem lenAt_le_ansLen {z : ℕ} (hz : z < g.nV + 1) : g.lenAt z ≤ g.ansLen :=
  Finset.le_sup (f := fun x : Fin (g.nV + 1) => g.lenAt x.val) (mem_univ ⟨z, hz⟩)

/-! ## Significance -/

variable (g) in
/-- The bound on the significance of every generator. -/
def sigBound : ℕ :=
  (2 * g.ansLen + 4) * (3 + 8 * g.ansLen + 2 * g.ansLen ^ 2 + 2 * 4 ^ g.ansLen)

open Classical in
/-- The occurrences of any generator in the words of a challenge number at most `sigBound g`,
and none unless the generator belongs to the challenge. -/
theorem count_words_le (hx : x < g.nV + 1) (hy : y < g.nV + 1) (k : ℕ) :
    ((words g x y).map fun w => (wordCount k w : ℝ)).sum ≤
      if GenOK g x y k then (sigBound g : ℝ) else 0 := by
  split_ifs with hk
  · have hL1 := lenAt_le_ansLen hx
    have hL2 := lenAt_le_ansLen hy
    have h1 : ((words g x y).map fun w => (wordCount k w : ℝ)).sum ≤
        ((words g x y).map fun _ => ((g.lenAt x + g.lenAt y + 4 : ℕ) : ℝ)).sum := by
      apply List.sum_le_sum
      intro w hw
      exact_mod_cast (List.countP_le_length).trans (length_words_le hw)
    refine h1.trans ?_
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
    have hlen : (words g x y).length ≤
        3 + 8 * g.ansLen + 2 * g.ansLen ^ 2 + 2 * 4 ^ g.ansLen := by
      have h3 := length_consWords_le g x y
      have h4 : 2 ^ (g.lenAt x + g.lenAt y + 1) ≤ 2 * 4 ^ g.ansLen := by
        rw [pow_succ, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, mul_comm 2 (2 ^ _)]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h5 := lenRAt_le_lenAt (g := g) x
      have h6 := lenRAt_le_lenAt (g := g) y
      have h7 : g.lenAt x ^ 2 ≤ g.ansLen ^ 2 := Nat.pow_le_pow_left hL1 2
      have h8 : g.lenAt y ^ 2 ≤ g.ansLen ^ 2 := Nat.pow_le_pow_left hL2 2
      simp only [words, List.length_append, List.length_map, length_fixedLits, length_readWords]
      omega
    unfold sigBound
    have : ((g.lenAt x + g.lenAt y + 4 : ℕ) : ℝ) ≤ ((2 * g.ansLen + 4 : ℕ) : ℝ) := by
      exact_mod_cast (by omega)
    calc ((words g x y).length : ℝ) * ((g.lenAt x + g.lenAt y + 4 : ℕ) : ℝ)
        ≤ ((3 + 8 * g.ansLen + 2 * g.ansLen ^ 2 + 2 * 4 ^ g.ansLen : ℕ) : ℝ) *
            ((2 * g.ansLen + 4 : ℕ) : ℝ) := by
          gcongr
      _ = _ := by push_cast; ring
  · apply le_of_eq
    apply List.sum_eq_zero
    intro a ha
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
    have : wordCount k w = 0 := by
      unfold wordCount
      rw [List.countP_eq_zero]
      intro l hl hlk
      apply hk
      have := wordOK_words hw l hl
      simp only [decide_eq_true_eq] at hlk
      rwa [hlk] at this
    simp [this]

theorem sig_le (k : ℕ) : sig (assocTest g) k ≤ sigBound g := by
  rw [sig_eq, div_le_iff₀ (by exact_mod_cast qwTot_pos g)]
  unfold qwTot
  push_cast
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro x hx
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro y hy
  have := count_words_le (mem_range.mp hx) (mem_range.mp hy) k
  have h2 : ((words g x y).map fun w => (wordCount k w : ℝ)).sum ≤ sigBound g := by
    refine this.trans ?_
    split_ifs <;> simp
  calc (qw g x y : ℝ) * _ ≤ (qw g x y : ℝ) * sigBound g :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = _ := by ring

variable (g) in
/-- The weight of the question pairs at the vertex `x`, `m(x) = Σ_y (w(x, y) + w(y, x))`. -/
def mdeg (x : ℕ) : ℕ := ∑ y ∈ range (g.nV + 1), (qw g x y + qw g y x)

variable (g) in
theorem sum_mdeg : ∑ x ∈ range (g.nV + 1), mdeg g x = 2 * qwTot g := by
  unfold mdeg qwTot
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun x y => qw g y x)]
  ring

/-- The generators `X(x, i)` and `X(x', i')`, `i, i' < Λ`, coincide only when `x = x'`. -/
theorem genX_inj {x x' i i' : ℕ} (hi : i < g.ansLen) (hi' : i' < g.ansLen)
    (h : genX g x i = genX g x' i') : x = x' := by
  unfold genX at h
  have hL : 0 < g.ansLen := by omega
  have e1 : x = (x * g.ansLen + i) / g.ansLen := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt hi, zero_add]
  have e2 : x' = (x' * g.ansLen + i') / g.ansLen := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt hi', zero_add]
  rw [e1, e2, show x * g.ansLen + i = x' * g.ansLen + i' by omega]

theorem genX_ne_genJ (x i : ℕ) : genX g x i ≠ genJ := by unfold genX genJ; omega

/-- **Significance of a variable** (Proposition I:2283): `X(x, i)` has significance at most
`sigBound g · m(x) / W`. -/
theorem sig_genX_le {x i : ℕ} (hx : x < g.nV + 1) (hi : i < g.lenAt x) :
    sig (assocTest g) (genX g x i) ≤ sigBound g * mdeg g x / qwTot g := by
  rw [sig_eq]
  gcongr
  have hiL : i < g.ansLen := lt_of_lt_of_le hi (lenAt_le_ansLen hx)
  have key : ∀ x' ∈ range (g.nV + 1), ∀ y' ∈ range (g.nV + 1),
      (qw g x' y' : ℝ) * ((words g x' y').map fun w => (wordCount (genX g x i) w : ℝ)).sum ≤
        sigBound g * ((if x' = x then (qw g x' y' : ℝ) else 0) +
          (if y' = x then (qw g x' y' : ℝ) else 0)) := by
    intro x' hx' y' hy'
    have hc := count_words_le (mem_range.mp hx') (mem_range.mp hy') (genX g x i)
    have hq : (0 : ℝ) ≤ qw g x' y' := Nat.cast_nonneg _
    have hs : (0 : ℝ) ≤ sigBound g := Nat.cast_nonneg _
    have hA : (0 : ℝ) ≤ if x' = x then (qw g x' y' : ℝ) else 0 := by split_ifs <;> simp
    have hB : (0 : ℝ) ≤ if y' = x then (qw g x' y' : ℝ) else 0 := by split_ifs <;> simp
    split_ifs at hc with hk
    · have hor : x' = x ∨ y' = x := by
        rcases hk with h | ⟨i', hi', h⟩ | ⟨i', hi', h⟩
        · exact absurd h (genX_ne_genJ x i)
        · left
          exact (genX_inj hiL (lt_of_lt_of_le hi' (lenAt_le_ansLen (mem_range.mp hx'))) h).symm
        · right
          exact (genX_inj hiL (lt_of_lt_of_le hi' (lenAt_le_ansLen (mem_range.mp hy'))) h).symm
      have hle : (qw g x' y' : ℝ) * _ ≤ (qw g x' y' : ℝ) * sigBound g :=
        mul_le_mul_of_nonneg_left hc hq
      rcases hor with h | h
      · rw [if_pos h] at hA ⊢
        nlinarith
      · rw [if_pos h] at hB ⊢
        nlinarith
    · have h0 : (0 : ℝ) ≤ ((words g x' y').map fun w => (wordCount (genX g x i) w : ℝ)).sum :=
        List.sum_nonneg (fun a ha => by
          obtain ⟨w, _, rfl⟩ := List.mem_map.mp ha; exact Nat.cast_nonneg _)
      have : ((words g x' y').map fun w => (wordCount (genX g x i) w : ℝ)).sum = 0 := by
        linarith
      rw [this, mul_zero]
      positivity
  refine (sum_le_sum fun x' hx' => sum_le_sum fun y' hy' => key x' hx' y' hy').trans
    (le_of_eq ?_)
  simp only [← Finset.mul_sum, sum_add_distrib]
  congr 1
  unfold mdeg
  push_cast
  rw [sum_add_distrib, sum_comm (f := fun x' y' => if y' = x then (qw g x' y' : ℝ) else 0)]
  simp [Finset.sum_ite_eq', mem_range.mpr hx]

end MIPRE.Tailored.Sofic

end

/- MIPRE.Tailored.Sofic.Perturb -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# Perturbing an action to pass Checks 1–3

The construction of Proposition I:2267, on an action `τ` of the associated test's generators that
comes with a fixed-point-free involution `s` commuting with every letter (`SwapData`; the doubled
action of `MIPRE/Tailored/Sofic/Double.lean` has one):

1. `J₁ = invFix J₀`, the involution near `J₀ = τ(J)` (Claim I:2561);
2. `J₂`, the fixed-point-free involution near `J₁`, sending the fixed points of `J₁` along `s`
   (Claim I:2582);
3. at each vertex `x`, the variables `X(x, i)`, `i < ℓ(x)`, repaired by `commFix` with the central
   involution `J₂` (Claims I:2600 and I:2643 together, and the readable repair of the paper's
   last step); the other generators are unchanged.

The result `perturbed τ S` passes Checks 1–3 at every point (`checks_perturbed`). The distances
moved are bounded by the numbers of points at which the relations of Checks 1–3 fail
(`diffCard_J₂_le`, `diffCard_Xfix_le`, `card_bad_le`), which the next file bounds by the
probability of losing the test.
-/

namespace MIPRE.Tailored.Sofic

open SubgroupTestValue TailoredGameValue Finset

/-- A fixed-point-free involution of the points of `τ` commuting with every letter. -/
structure SwapData {n : ℕ} (τ : FiniteAction n) where
  s : Equiv.Perm (Fin τ.N)
  invol : ∀ q, s (s q) = q
  free : ∀ q, s q ≠ q
  comm : ∀ l q, τ.letterPerm l (s q) = s (τ.letterPerm l q)

/-- The swap of the doubled action. -/
def dblSwapData {n : ℕ} (σ : FiniteAction n) : SwapData (double σ) where
  s := dblSwap σ
  invol := dblSwap_invol σ
  free := dblSwap_free σ
  comm := dblSwap_comm σ

variable {g : TailoredGameData} (τ : FiniteAction (nGen g)) (S : SwapData τ)

/-- `J₀ = τ(J)`. -/
abbrev J₀ : Equiv.Perm (Fin τ.N) := genPerm τ genJ

/-- Step 1: the involution `J₁` near `J₀`. -/
def J₁ : Equiv.Perm (Fin τ.N) := invFix (J₀ τ)

theorem J₁_comm (q : Fin τ.N) : J₁ τ (S.s q) = S.s (J₁ τ q) :=
  invFix_comm _ _ (S.comm (genJ, false)) q

/-- Step 2: the fixed-point-free involution `J₂` near `J₁`. -/
def J₂ : Equiv.Perm (Fin τ.N) :=
  fpfFix (J₁ τ) S.s (invFix_invol _) S.invol (J₁_comm τ S)

theorem J₂_invol (q : Fin τ.N) : J₂ τ S (J₂ τ S q) = q := fpfFix_invol q

theorem J₂_free (q : Fin τ.N) : J₂ τ S q ≠ q := fpfFix_free S.free q

/-- The variables at the vertex `x`. -/
abbrev Xv (g : TailoredGameData) (τ : FiniteAction (nGen g)) (x : ℕ) : ℕ → Equiv.Perm (Fin τ.N) :=
  fun i => genPerm τ (genX g x i)

/-- Step 3: the repaired variables at the vertex `x`. -/
noncomputable def Xfix (x i : ℕ) : Equiv.Perm (Fin τ.N) :=
  commFix (Xv g τ x) (g.lenAt x) (g.lenRAt x) (J₂ τ S) i

/-- The perturbed generators: `J₂` for `J`, the repaired variables for the `X(x, i)`, `i < ℓ(x)`,
and the other generators unchanged. -/
noncomputable def ρPert (k : Fin (nGen g)) : Equiv.Perm (Fin τ.N) :=
  if k.val = genJ then J₂ τ S
  else if (k.val - 1) / g.ansLen < g.nV + 1 ∧
      (k.val - 1) % g.ansLen < g.lenAt ((k.val - 1) / g.ansLen) then
    Xfix τ S ((k.val - 1) / g.ansLen) ((k.val - 1) % g.ansLen)
  else τ.σ k

/-- **The perturbed action.** -/
noncomputable def perturbed : FiniteAction (nGen g) := withPerms τ (ρPert τ S)

theorem genX_lt_nGen {x i : ℕ} (hx : x < g.nV + 1) (hi : i < g.ansLen) :
    genX g x i < nGen g := by
  unfold genX nGen
  have : x * g.ansLen + g.ansLen ≤ (g.nV + 1) * g.ansLen := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hx
  omega

theorem genJ_lt_nGen : genJ < nGen g := by unfold genJ nGen; omega

theorem genPerm_eq (σ : FiniteAction (nGen g)) {k : ℕ} (hk : k < nGen g) :
    genPerm σ k = σ.σ ⟨k, hk⟩ := by
  simp [genPerm, FiniteAction.letterPerm, hk]

theorem genX_decode {x i : ℕ} (hi : i < g.ansLen) :
    (genX g x i - 1) / g.ansLen = x ∧ (genX g x i - 1) % g.ansLen = i := by
  have hL : 0 < g.ansLen := by omega
  have e : genX g x i - 1 = i + g.ansLen * x := by unfold genX; rw [Nat.mul_comm]; omega
  rw [e, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt hi, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hi]
  exact ⟨rfl, rfl⟩

theorem perturbed_J : genPerm (perturbed τ S) genJ = J₂ τ S := by
  rw [genPerm_eq _ genJ_lt_nGen]
  simp [perturbed, ρPert]

theorem perturbed_X {x i : ℕ} (hx : x < g.nV + 1) (hi : i < g.lenAt x) :
    genPerm (perturbed τ S) (genX g x i) = Xfix τ S x i := by
  have hiL : i < g.ansLen := lt_of_lt_of_le hi (lenAt_le_ansLen hx)
  rw [genPerm_eq _ (genX_lt_nGen hx hiL)]
  obtain ⟨h1, h2⟩ := genX_decode (g := g) (x := x) hiL
  simp only [perturbed, withPerms, ρPert]
  rw [if_neg (genX_ne_genJ x i), h1, h2, if_pos ⟨hx, hi⟩]

theorem perturbed_other (k : Fin (nGen g)) (hk : k.val ≠ genJ)
    (hx : ¬((k.val - 1) / g.ansLen < g.nV + 1 ∧
      (k.val - 1) % g.ansLen < g.lenAt ((k.val - 1) / g.ansLen))) :
    ρPert τ S k = τ.σ k := by
  simp only [ρPert]
  rw [if_neg hk, if_neg hx]

/-- **The perturbed action passes Checks 1–3** (Proposition I:2267). -/
theorem checks_perturbed : Checks g (perturbed τ S) where
  J_invol p := by rw [perturbed_J]; exact J₂_invol τ S p
  J_free p := by rw [perturbed_J]; exact J₂_free τ S p
  J_comm x i hx hi := by
    rw [perturbed_J, perturbed_X τ S hx hi]
    exact commFix_J (J₂_invol τ S) hi
  X_invol x i hx hi p := by
    rw [perturbed_X τ S hx hi]
    exact commFix_invol i p
  X_comm x i i' hx hi hi' := by
    rw [perturbed_X τ S hx hi, perturbed_X τ S hx hi']
    exact commFix_comm hi hi'
  readable x i hx hi p := by
    rw [perturbed_J, perturbed_X τ S hx (lt_of_lt_of_le hi (lenRAt_le_lenAt x))]
    exact commFix_readable (lenRAt_le_lenAt x) hi p

/-! ## Distances -/

/-- The number of fixed points of `J₀`. -/
def fixJ : ℕ := (univ.filter fun q => J₀ τ q = q).card

/-- The number of points `J₀²` moves. -/
def sqJ : ℕ := (univ.filter fun q => J₀ τ (J₀ τ q) ≠ q).card

theorem diffCard_J₂_le : diffCard (J₂ τ S) (J₀ τ) ≤ fixJ τ + 2 * sqJ τ := by
  have h1 : diffCard (J₁ τ) (J₀ τ) ≤ sqJ τ := diffCard_invFix _
  have h2 : diffCard (J₂ τ S) (J₁ τ) ≤ (univ.filter fun q => J₁ τ q = q).card := diffCard_fpfFix
  have h3 : (univ.filter fun q => J₁ τ q = q).card ≤ fixJ τ + diffCard (J₁ τ) (J₀ τ) := by
    unfold fixJ diffCard
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro q
    simp only [mem_filter, mem_univ, true_and, mem_union]
    intro h
    by_cases h' : J₀ τ q = q
    · exact Or.inl h'
    · right; rw [h]; exact fun e => h' e.symm
  have := diffCard_triangle (J₂ τ S) (J₁ τ) (J₀ τ)
  omega

/-- The points at which the relations of Checks 1–3 at `x` fail for the variables and `J₂`. -/
noncomputable def badX (x : ℕ) : ℕ := by
  classical
  exact (univ.filter fun q => ¬LocGood (Xv g τ x) (g.lenAt x) (g.lenRAt x) (J₂ τ S) q).card

theorem diffCard_Xfix_le {x i : ℕ} (hi : i < g.lenAt x) :
    diffCard (Xfix τ S x i) (genPerm τ (genX g x i)) ≤ 2 ^ (g.lenAt x + 1) * badX τ S x := by
  classical
  have := diffCard_commFix (X := Xv g τ x) (ℓR := g.lenRAt x) (J := J₂ τ S) hi
  unfold badX Xfix
  convert this using 3

/-- The relations at `x`, for `J₀`, each failing at no more than `B` points. -/
structure LocalBounds (x B : ℕ) : Prop where
  comm : ∀ i < g.lenAt x, ∀ j < g.lenAt x,
    (univ.filter fun q => genPerm τ (genX g x i) (genPerm τ (genX g x j) q) ≠
      genPerm τ (genX g x j) (genPerm τ (genX g x i) q)).card ≤ B
  sq : ∀ i < g.lenAt x,
    (univ.filter fun q => genPerm τ (genX g x i) (genPerm τ (genX g x i) q) ≠ q).card ≤ B
  J : ∀ i < g.lenAt x,
    (univ.filter fun q => J₀ τ (genPerm τ (genX g x i) q) ≠
      genPerm τ (genX g x i) (J₀ τ q)).card ≤ B
  read : ∀ i < g.lenRAt x,
    (univ.filter fun q => ¬(genPerm τ (genX g x i) q = q ∨
      J₀ τ (genPerm τ (genX g x i) q) = q)).card ≤ B

/-- The challenges at `(x, y)` and `(y, x)` bound the relations at `x`. -/
theorem localBounds_left (x y : ℕ) : LocalBounds τ x (npass τ g x y) where
  comm _ hi _ hj := card_XX_le τ (Or.inl rfl) hi hj
  sq _ hi := card_X_sq_le τ (Or.inl rfl) hi
  J _ hi := card_JX_le τ (Or.inl rfl) hi
  read _ hi := card_read_le τ (Or.inl rfl) hi

theorem localBounds_right (x y : ℕ) : LocalBounds τ x (npass τ g y x) where
  comm _ hi _ hj := card_XX_le τ (Or.inr rfl) hi hj
  sq _ hi := card_X_sq_le τ (Or.inr rfl) hi
  J _ hi := card_JX_le τ (Or.inr rfl) hi
  read _ hi := card_read_le τ (Or.inr rfl) hi

/-- A union bound over the indices below `ℓ`. -/
private theorem card_exists_lt_le {α : Type*} [Fintype α] [DecidableEq α] (ℓ : ℕ)
    (P : ℕ → α → Prop) [∀ i, DecidablePred (P i)] (B : ℕ)
    (h : ∀ i < ℓ, (univ.filter (P i)).card ≤ B) :
    (univ.filter fun q => ∃ i < ℓ, P i q).card ≤ ℓ * B := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have h1 : (univ.filter fun q => ∃ i < ℓ + 1, P i q) ⊆
        (univ.filter fun q => ∃ i < ℓ, P i q) ∪ univ.filter (P ℓ) := by
      intro q
      simp only [mem_filter, mem_univ, true_and, mem_union]
      rintro ⟨i, hi, hP⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact Or.inl ⟨i, hi, hP⟩
      · exact Or.inr hP
    refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
    have := ih (fun i hi => h i (by omega))
    have := h ℓ (by omega)
    rw [Nat.succ_mul]
    omega

/-- The bad points at `x` number at most `(ℓ² + 3ℓ) B + 3ℓ d(J₂, J₀)`. -/
theorem card_bad_le {x B : ℕ} (hB : LocalBounds τ x B) :
    badX τ S x ≤ (g.lenAt x ^ 2 + 3 * g.lenAt x) * B +
      3 * g.lenAt x * diffCard (J₂ τ S) (J₀ τ) := by
  classical
  set ℓ := g.lenAt x
  set dJ := diffCard (J₂ τ S) (J₀ τ)
  set X := Xv g τ x
  set J := J₂ τ S
  have hdJ' : (univ.filter fun q => J q ≠ J₀ τ q).card = dJ := rfl
  -- the four kinds of failure
  have hsub : (univ.filter fun q => ¬LocGood X ℓ (g.lenRAt x) J q) ⊆
      (((univ.filter fun q => ∃ i < ℓ, ∃ j < ℓ, X i (X j q) ≠ X j (X i q)) ∪
        univ.filter fun q => ∃ i < ℓ, X i (X i q) ≠ q) ∪
        univ.filter fun q => ∃ i < ℓ, J (X i q) ≠ X i (J q)) ∪
        univ.filter fun q => ∃ i < g.lenRAt x, ¬(X i q = q ∨ X i q = J q) := by
    intro q
    simp only [mem_filter, mem_univ, true_and, mem_union]
    intro h
    by_contra h'
    simp only [not_or, not_exists, not_and, not_not] at h'
    exact h ⟨h'.1.1.1, h'.1.1.2, h'.1.2, fun i hi => or_iff_not_imp_left.mpr (h'.2 i hi)⟩
  have hc1 : (univ.filter fun q => ∃ i < ℓ, ∃ j < ℓ, X i (X j q) ≠ X j (X i q)).card ≤
      ℓ * (ℓ * B) :=
    card_exists_lt_le ℓ _ _ (fun i hi =>
      card_exists_lt_le ℓ (fun j q => X i (X j q) ≠ X j (X i q)) B (fun j hj => hB.comm i hi j hj))
  have hc2 : (univ.filter fun q => ∃ i < ℓ, X i (X i q) ≠ q).card ≤ ℓ * B :=
    card_exists_lt_le ℓ _ _ (fun i hi => hB.sq i hi)
  have hc3 : (univ.filter fun q => ∃ i < ℓ, J (X i q) ≠ X i (J q)).card ≤ ℓ * (B + 2 * dJ) := by
    refine card_exists_lt_le ℓ _ _ (fun i hi => ?_)
    have hXi : (univ.filter fun q => J (X i q) ≠ J₀ τ (X i q)).card = dJ :=
      card_filter_comp_perm (X i) (fun q => J q ≠ J₀ τ q)
    have hsub' : (univ.filter fun q => J (X i q) ≠ X i (J q)) ⊆
        ((univ.filter fun q => J₀ τ (X i q) ≠ X i (J₀ τ q)) ∪
          univ.filter fun q => J (X i q) ≠ J₀ τ (X i q)) ∪ univ.filter fun q => J q ≠ J₀ τ q := by
      intro q
      simp only [mem_filter, mem_univ, true_and, mem_union]
      intro h
      by_contra h'
      simp only [not_or, not_not] at h'
      apply h
      rw [h'.1.2, h'.2]
      exact h'.1.1
    refine (card_le_card hsub').trans ((card_union_le _ _).trans ?_)
    have := card_union_le (univ.filter fun q => J₀ τ (X i q) ≠ X i (J₀ τ q))
      (univ.filter fun q => J (X i q) ≠ J₀ τ (X i q))
    have : (univ.filter fun q => J₀ τ (X i q) ≠ X i (J₀ τ q)).card ≤ B := hB.J i hi
    omega
  have hc4 : (univ.filter fun q => ∃ i < g.lenRAt x, ¬(X i q = q ∨ X i q = J q)).card ≤
      g.lenRAt x * (B + dJ) := by
    refine card_exists_lt_le _ _ _ (fun i hi => ?_)
    have hinv : (univ.filter fun q => J⁻¹ q ≠ (J₀ τ)⁻¹ q).card = dJ := diffCard_inv _ _
    have hJinv : ∀ q, J⁻¹ q = J q := by
      intro q; rw [Equiv.Perm.inv_eq_iff_eq]; exact (J₂_invol τ S q).symm
    have hsub' : (univ.filter fun q => ¬(X i q = q ∨ X i q = J q)) ⊆
        (univ.filter fun q => ¬(X i q = q ∨ J₀ τ (X i q) = q)) ∪
          univ.filter fun q => J⁻¹ q ≠ (J₀ τ)⁻¹ q := by
      intro q
      simp only [mem_filter, mem_univ, true_and, mem_union]
      intro h
      by_contra h'
      rw [not_or, not_not, not_not] at h'
      apply h
      rcases h'.1 with h1 | h1
      · exact Or.inl h1
      · right
        rw [← hJinv, h'.2, eq_comm, Equiv.Perm.inv_eq_iff_eq]
        exact h1.symm
    refine (card_le_card hsub').trans ((card_union_le _ _).trans ?_)
    have : (univ.filter fun q => ¬(X i q = q ∨ J₀ τ (X i q) = q)).card ≤ B := hB.read i hi
    omega
  have hR : g.lenRAt x ≤ ℓ := lenRAt_le_lenAt x
  unfold badX
  refine (card_le_card hsub).trans ?_
  refine (card_union_le _ _).trans ?_
  have := card_union_le
    ((univ.filter fun q => ∃ i < ℓ, ∃ j < ℓ, X i (X j q) ≠ X j (X i q)) ∪
        univ.filter fun q => ∃ i < ℓ, X i (X i q) ≠ q)
    (univ.filter fun q => ∃ i < ℓ, J (X i q) ≠ X i (J q))
  have := card_union_le (univ.filter fun q => ∃ i < ℓ, ∃ j < ℓ, X i (X j q) ≠ X j (X i q))
    (univ.filter fun q => ∃ i < ℓ, X i (X i q) ≠ q)
  have h4 : g.lenRAt x * (B + dJ) ≤ ℓ * (B + dJ) := Nat.mul_le_mul_right _ hR
  nlinarith

end MIPRE.Tailored.Sofic

end

/- MIPRE.Tailored.Sofic.Soundness -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# An almost optimal action is near one passing Checks 1–3

Paper I, the soundness of Theorem I:2126 up to Proposition I:2279: Propositions I:2267
(perturbation) and I:2283 (significance), combined through the robustness claim I:1480. If a
finite action `σ` has value at least `1 - ε` in the associated test `assocTest g`, some finite
action `σ'` passes Checks 1–3 at every point and has value at least
`1 - 300 (Λ + 1)⁴ 2^{4(Λ + 1)} ε`, `Λ = g.ansLen` (`exists_checks_of_value`).

The proof: `σ'` is the perturbation (`MIPRE/Tailored/Sofic/Perturb.lean`) of the doubled action
`τ = σ ⊕ σ`, which has the same value. Writing `Lose = Σ_{x,y} w(x, y) · #{points failing the
challenge at (x, y)}`, the value bound says `Lose ≤ ε |τ| W`. `J₀` fixes, and `J₀²` moves, no
more points than fail any challenge, so `d(J₂, J₀) ≤ 3 Lose / W`. At the vertex `x`, every
relation of Checks 1–3 fails at no more points than fail the challenge at `(x, y)` or at
`(y, x)`, so weighting by `m(x) = Σ_y (w(x, y) + w(y, x))` gives
`m(x) · #bad(x) ≤ (Λ² + 3Λ) D_x + 3Λ m(x) d(J₂, J₀)` with `Σ_x D_x = 2 Lose`. The significance of
`X(x, i)` carries the factor `m(x) / W` (`sig_genX_le`), which turns these per-vertex bounds into
a bound in terms of `Lose`, and so of `ε`. These are the paper's per-vertex losing probabilities
`ε_x`, with `m(x) ε_x = D_x / |τ|`.
-/

namespace MIPRE.Tailored.Sofic

open SubgroupTestValue TailoredGameValue Finset

variable {g : TailoredGameData}

/-! ## Reindexing the generators -/

private theorem sum_range_mul (L : ℕ) (h : ℕ → ℝ) :
    ∀ a, ∑ j ∈ range (a * L), h j = ∑ x ∈ range a, ∑ i ∈ range L, h (x * L + i)
  | 0 => by simp
  | a + 1 => by
    rw [Nat.succ_mul, sum_range_add, sum_range_mul L h a, sum_range_succ]

/-- The generators are `J` and the `X(x, i)`, `x ≤ nV`, `i < Λ`. -/
theorem sum_gens (F : ℕ → ℝ) :
    ∑ k : Fin (nGen g), F k = F genJ +
      ∑ x ∈ range (g.nV + 1), ∑ i ∈ range g.ansLen, F (genX g x i) := by
  rw [Fin.sum_univ_eq_sum_range F (nGen g)]
  unfold nGen
  rw [add_comm 1, sum_range_succ', sum_range_mul g.ansLen (fun k => F (k + 1)), add_comm]
  congr 1
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro i _
  unfold genX
  congr 1
  ring

/-! ## The losing mass -/

variable (τ : FiniteAction (nGen g))

/-- The weighted number of (challenge, point) pairs failing: `Lose = Σ_{x,y} w(x, y) · #fail`. -/
def lose (g : TailoredGameData) (τ : FiniteAction (nGen g)) : ℕ :=
  ∑ x ∈ range (g.nV + 1), ∑ y ∈ range (g.nV + 1), qw g x y * npass τ g x y

theorem one_sub_value : 1 - (assocTest g).value τ = (lose g τ : ℝ) / (τ.N * qwTot g) := by
  have hN : (0 : ℝ) < τ.N := by exact_mod_cast τ.N_pos
  have hW : (0 : ℝ) < qwTot g := by exact_mod_cast qwTot_pos g
  have hp : ∀ x y, τ.passProb (words g x y) (clauses g x y) = 1 - (npass τ g x y : ℝ) / τ.N := by
    intro x y
    unfold FiniteAction.passProb npass
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin τ.N)))
      (fun q => τ.Passes (words g x y) (clauses g x y) q)
    rw [card_univ, Fintype.card_fin] at this
    field_simp
    rw [eq_sub_iff_add_eq]
    exact_mod_cast this
  have hsum : ∑ x ∈ range (g.nV + 1), ∑ y ∈ range (g.nV + 1),
      (qw g x y : ℝ) * (1 - (npass τ g x y : ℝ) / τ.N) = (qwTot g : ℝ) - (lose g τ : ℝ) / τ.N := by
    unfold lose qwTot
    push_cast
    rw [Finset.sum_div, ← sum_sub_distrib]
    apply sum_congr rfl; intro x _
    rw [Finset.sum_div, ← sum_sub_distrib]
    apply sum_congr rfl; intro y _
    ring
  rw [value_eq]
  simp only [hp]
  rw [hsum]
  field_simp
  ring

theorem lose_le {ε : ℝ} (h : 1 - ε ≤ (assocTest g).value τ) :
    (lose g τ : ℝ) ≤ ε * τ.N * qwTot g := by
  have hN : (0 : ℝ) < τ.N := by exact_mod_cast τ.N_pos
  have hW : (0 : ℝ) < qwTot g := by exact_mod_cast qwTot_pos g
  have := one_sub_value τ
  have h2 : (lose g τ : ℝ) / (τ.N * qwTot g) ≤ ε := by linarith
  rw [div_le_iff₀ (by positivity)] at h2
  linarith

/-- A count bounded by every challenge's failures is bounded by `Lose / W`. -/
theorem mul_qwTot_le_lose {c : ℕ} (h : ∀ x y, c ≤ npass τ g x y) : c * qwTot g ≤ lose g τ := by
  unfold lose qwTot
  rw [mul_comm, sum_mul]
  apply sum_le_sum; intro x _
  rw [sum_mul]
  apply sum_le_sum; intro y _
  exact Nat.mul_le_mul_left _ (h x y)

theorem diffCard_J₂_mul_le (S : SwapData τ) :
    diffCard (J₂ τ S) (J₀ τ) * qwTot g ≤ 3 * lose g τ := by
  have h1 := mul_qwTot_le_lose τ (c := fixJ τ) (fun x y => card_J_fixed_le τ g x y)
  have h2 := mul_qwTot_le_lose τ (c := sqJ τ) (fun x y => card_J_sq_le τ g x y)
  have h3 := Nat.mul_le_mul_right (qwTot g) (diffCard_J₂_le τ S)
  nlinarith

/-- The weighted failures at the vertex `x`. -/
def loseAt (g : TailoredGameData) (τ : FiniteAction (nGen g)) (x : ℕ) : ℕ :=
  ∑ y ∈ range (g.nV + 1), (qw g x y * npass τ g x y + qw g y x * npass τ g y x)

theorem sum_loseAt : ∑ x ∈ range (g.nV + 1), loseAt g τ x = 2 * lose g τ := by
  unfold loseAt lose
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun x y => qw g y x * npass τ g y x)]
  ring

theorem mdeg_mul_bad_le (S : SwapData τ) {x : ℕ} (hx : x < g.nV + 1) :
    mdeg g x * badX τ S x ≤ (g.ansLen ^ 2 + 3 * g.ansLen) * loseAt g τ x +
      3 * g.ansLen * diffCard (J₂ τ S) (J₀ τ) * mdeg g x := by
  have hL := lenAt_le_ansLen hx
  have hb : ∀ B, LocalBounds τ x B → badX τ S x ≤ (g.ansLen ^ 2 + 3 * g.ansLen) * B +
      3 * g.ansLen * diffCard (J₂ τ S) (J₀ τ) := by
    intro B hB
    refine (card_bad_le τ S hB).trans ?_
    have : g.lenAt x ^ 2 ≤ g.ansLen ^ 2 := Nat.pow_le_pow_left hL 2
    have h1 : (g.lenAt x ^ 2 + 3 * g.lenAt x) * B ≤ (g.ansLen ^ 2 + 3 * g.ansLen) * B :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : 3 * g.lenAt x * diffCard (J₂ τ S) (J₀ τ) ≤
        3 * g.ansLen * diffCard (J₂ τ S) (J₀ τ) := Nat.mul_le_mul_right _ (by omega)
    omega
  unfold mdeg loseAt
  rw [sum_mul, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro y _
  have h1 := Nat.mul_le_mul_left (qw g x y) (hb _ (localBounds_left τ x y))
  have h2 := Nat.mul_le_mul_left (qw g y x) (hb _ (localBounds_right τ x y))
  nlinarith

/-! ## The weighted distance -/

/-- The significance-weighted distance from `τ` to its perturbation, generator by generator:
`J` contributes `sig(J) d(J₂, J₀)`, the variables at `x` at most `Λ` times
`sig(X(x, ·)) · 2^{Λ+1} #bad(x) / |τ|`. -/
theorem weighted_dist_le (S : SwapData τ) :
    ∑ k : Fin (nGen g), sig (assocTest g) k * dH (τ.σ k) (ρPert τ S k) ≤
      (sigBound g : ℝ) * diffCard (J₂ τ S) (J₀ τ) / τ.N +
        g.ansLen * (sigBound g * 2 ^ (g.ansLen + 1) / (qwTot g * τ.N)) *
          ∑ x ∈ range (g.nV + 1), (mdeg g x * badX τ S x : ℝ) := by
  classical
  have hN : (0 : ℝ) < τ.N := by exact_mod_cast τ.N_pos
  have hW : (0 : ℝ) < qwTot g := by exact_mod_cast qwTot_pos g
  have hsB : (0 : ℝ) ≤ sigBound g := Nat.cast_nonneg _
  set F : ℕ → ℝ := fun k => if h : k < nGen g then
    sig (assocTest g) k * dH (τ.σ ⟨k, h⟩) (ρPert τ S ⟨k, h⟩) else 0 with hF
  have hsum : ∑ k : Fin (nGen g), sig (assocTest g) k * dH (τ.σ k) (ρPert τ S k) =
      ∑ k : Fin (nGen g), F k := by
    apply sum_congr rfl; intro k _
    simp only [hF, dif_pos k.2]
  rw [hsum, sum_gens F]
  have hdH : ∀ (a b : Equiv.Perm (Fin τ.N)), dH a b = (diffCard b a : ℝ) / τ.N := by
    intro a b; simp [dH, diffCard_comm]
  -- the generator `J`
  have hJ : F genJ ≤ (sigBound g : ℝ) * diffCard (J₂ τ S) (J₀ τ) / τ.N := by
    simp only [hF, dif_pos genJ_lt_nGen]
    have e1 : τ.σ ⟨genJ, genJ_lt_nGen⟩ = J₀ τ := (genPerm_eq τ genJ_lt_nGen).symm
    have e2 : ρPert τ S ⟨genJ, genJ_lt_nGen⟩ = J₂ τ S := by simp [ρPert]
    rw [e1, e2, hdH, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (sig_le genJ) (by positivity)
  -- the variables
  have hX : ∀ x ∈ range (g.nV + 1), ∀ i ∈ range g.ansLen, F (genX g x i) ≤
      sigBound g * 2 ^ (g.ansLen + 1) / (qwTot g * τ.N) * (mdeg g x * badX τ S x : ℝ) := by
    intro x hx i hi
    have hx' := mem_range.mp hx
    have hi' := mem_range.mp hi
    have hlt := genX_lt_nGen hx' hi'
    have hRHS : (0 : ℝ) ≤ sigBound g * 2 ^ (g.ansLen + 1) / (qwTot g * τ.N) *
        (mdeg g x * badX τ S x : ℝ) := by positivity
    simp only [hF, dif_pos hlt]
    have e1 : τ.σ ⟨genX g x i, hlt⟩ = genPerm τ (genX g x i) := (genPerm_eq τ hlt).symm
    by_cases hix : i < g.lenAt x
    · have e2 : ρPert τ S ⟨genX g x i, hlt⟩ = Xfix τ S x i := by
        rw [← perturbed_X τ S hx' hix, genPerm_eq _ hlt]; rfl
      rw [e1, e2, hdH]
      have h1 := sig_genX_le hx' hix
      have h2 : (diffCard (Xfix τ S x i) (genPerm τ (genX g x i)) : ℝ) ≤
          2 ^ (g.ansLen + 1) * badX τ S x := by
        have := diffCard_Xfix_le τ S hix
        have h3 : 2 ^ (g.lenAt x + 1) ≤ 2 ^ (g.ansLen + 1) :=
          Nat.pow_le_pow_right (by norm_num) (by have := lenAt_le_ansLen hx'; omega)
        exact_mod_cast this.trans (Nat.mul_le_mul_right _ h3)
      have hsig0 : 0 ≤ sig (assocTest g) (genX g x i) := sig_nonneg _ _
      calc sig (assocTest g) (genX g x i) * ((diffCard (Xfix τ S x i)
            (genPerm τ (genX g x i)) : ℝ) / τ.N)
          ≤ (sigBound g * mdeg g x / qwTot g) * ((2 ^ (g.ansLen + 1) * badX τ S x : ℝ) / τ.N) := by
            gcongr
        _ = _ := by field_simp
    · have e2 : ρPert τ S ⟨genX g x i, hlt⟩ = τ.σ ⟨genX g x i, hlt⟩ := by
        apply perturbed_other τ S _ (genX_ne_genJ x i)
        obtain ⟨d1, d2⟩ := genX_decode (g := g) (x := x) hi'
        simp only [d1, d2]
        exact fun h => hix h.2
      rw [e2, hdH, diffCard_self]
      simpa using hRHS
  have hXsum : ∑ x ∈ range (g.nV + 1), ∑ i ∈ range g.ansLen, F (genX g x i) ≤
      g.ansLen * (sigBound g * 2 ^ (g.ansLen + 1) / (qwTot g * τ.N)) *
        ∑ x ∈ range (g.nV + 1), (mdeg g x * badX τ S x : ℝ) := by
    rw [mul_sum]
    apply sum_le_sum; intro x hx
    refine (sum_le_sum (hX x hx)).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    ring
  linarith

/-- **Perturbation and robustness combined**: if `τ` has value at least `1 - ε`, its
perturbation has value at least `1 - sigBound · ε (3 + 2^{Λ+1}(2Λ³ + 24Λ²))`. -/
theorem value_perturbed_ge (S : SwapData τ) {ε : ℝ} (h : 1 - ε ≤ (assocTest g).value τ) :
    1 - (1 + (sigBound g : ℝ) * (3 + 2 ^ (g.ansLen + 1) *
      (2 * (g.ansLen : ℝ) ^ 3 + 24 * (g.ansLen : ℝ) ^ 2))) * ε ≤
        (assocTest g).value (perturbed τ S) := by
  have hN : (0 : ℝ) < τ.N := by exact_mod_cast τ.N_pos
  have hW : (0 : ℝ) < qwTot g := by exact_mod_cast qwTot_pos g
  have hL := lose_le τ h
  have hε : 0 ≤ ε := by
    have : (0 : ℝ) ≤ lose g τ := Nat.cast_nonneg _
    have : 0 ≤ ε * (τ.N * qwTot g) := by nlinarith
    exact nonneg_of_mul_nonneg_left this (by positivity)
  -- the distance of `J`
  have hdJ : (diffCard (J₂ τ S) (J₀ τ) : ℝ) ≤ 3 * ε * τ.N := by
    have := diffCard_J₂_mul_le τ S
    have h' : (diffCard (J₂ τ S) (J₀ τ) : ℝ) * qwTot g ≤ 3 * lose g τ := by exact_mod_cast this
    have : (diffCard (J₂ τ S) (J₀ τ) : ℝ) * qwTot g ≤ (3 * ε * τ.N) * qwTot g := by nlinarith
    exact le_of_mul_le_mul_right this hW
  -- the bad points
  have hbad : ∑ x ∈ range (g.nV + 1), (mdeg g x * badX τ S x : ℝ) ≤
      ((g.ansLen : ℝ) ^ 2 + 3 * g.ansLen) * (2 * (ε * τ.N * qwTot g)) +
        3 * g.ansLen * (3 * ε * τ.N) * (2 * qwTot g) := by
    have h1 : ∑ x ∈ range (g.nV + 1), (mdeg g x * badX τ S x : ℝ) ≤
        ∑ x ∈ range (g.nV + 1), (((g.ansLen : ℝ) ^ 2 + 3 * g.ansLen) * loseAt g τ x +
          3 * g.ansLen * diffCard (J₂ τ S) (J₀ τ) * mdeg g x) := by
      apply sum_le_sum; intro x hx
      exact_mod_cast mdeg_mul_bad_le τ S (mem_range.mp hx)
    refine h1.trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have e1 : ∑ x ∈ range (g.nV + 1), (loseAt g τ x : ℝ) = 2 * lose g τ := by
      exact_mod_cast sum_loseAt τ
    have e2 : ∑ x ∈ range (g.nV + 1), (mdeg g x : ℝ) = 2 * qwTot g := by
      exact_mod_cast sum_mdeg g
    rw [e1, e2]
    have hL0 : (0 : ℝ) ≤ g.ansLen := Nat.cast_nonneg _
    have hq : (0 : ℝ) ≤ (g.ansLen : ℝ) ^ 2 + 3 * g.ansLen := by positivity
    gcongr
  have hrob : |(assocTest g).value τ - (assocTest g).value (withPerms τ (ρPert τ S))| ≤
      ∑ k : Fin (nGen g), sig (assocTest g) k * dH (τ.σ k) (ρPert τ S k) :=
    abs_value_sub_le (assocTest g) τ (ρPert τ S)
  have hdist := weighted_dist_le τ S
  have hsB : (0 : ℝ) ≤ sigBound g := Nat.cast_nonneg _
  have hA : (0 : ℝ) ≤ 2 ^ (g.ansLen + 1) := by positivity
  have hL0 : (0 : ℝ) ≤ g.ansLen := Nat.cast_nonneg _
  -- bound the two terms of the weighted distance
  have t1 : (sigBound g : ℝ) * diffCard (J₂ τ S) (J₀ τ) / τ.N ≤ sigBound g * (3 * ε) := by
    rw [div_le_iff₀ hN]
    nlinarith
  have t2 : g.ansLen * (sigBound g * 2 ^ (g.ansLen + 1) / (qwTot g * τ.N)) *
      ∑ x ∈ range (g.nV + 1), (mdeg g x * badX τ S x : ℝ) ≤
      sigBound g * 2 ^ (g.ansLen + 1) *
        (2 * (g.ansLen : ℝ) ^ 3 + 24 * (g.ansLen : ℝ) ^ 2) * ε := by
    have hc : (0 : ℝ) ≤ g.ansLen * (sigBound g * 2 ^ (g.ansLen + 1) / (qwTot g * τ.N)) := by
      positivity
    refine (mul_le_mul_of_nonneg_left hbad hc).trans (le_of_eq ?_)
    field_simp
    ring
  have hval : (assocTest g).value (perturbed τ S) = (assocTest g).value (withPerms τ (ρPert τ S)) :=
    rfl
  rw [hval]
  have := (abs_le.mp hrob).2
  have e : 1 - (1 + (sigBound g : ℝ) * (3 + 2 ^ (g.ansLen + 1) *
      (2 * (g.ansLen : ℝ) ^ 3 + 24 * (g.ansLen : ℝ) ^ 2))) * ε =
      (1 - ε) - ((sigBound g : ℝ) * (3 * ε) + sigBound g * 2 ^ (g.ansLen + 1) *
        (2 * (g.ansLen : ℝ) ^ 3 + 24 * (g.ansLen : ℝ) ^ 2) * ε) := by ring
  rw [e]
  linarith

/-- `1 + sigBound · (3 + 2^{Λ+1}(2Λ³ + 24Λ²)) ≤ 300 (Λ + 1)⁴ 2^{4(Λ + 1)}`. -/
theorem numeric_bound (L : ℕ) :
    1 + (((2 * L + 4) * (3 + 8 * L + 2 * L ^ 2 + 2 * 4 ^ L) : ℕ) : ℝ) *
      (3 + 2 ^ (L + 1) * (2 * (L : ℝ) ^ 3 + 24 * (L : ℝ) ^ 2)) ≤
      300 * ((L : ℝ) + 1) ^ 4 * 2 ^ (4 * (L + 1)) := by
  set A : ℝ := 2 ^ L with hA
  have hA1 : 1 ≤ A := one_le_pow₀ (by norm_num)
  have hLA : (L : ℝ) + 1 ≤ A := by
    have h := (Nat.cast_le (α := ℝ)).mpr (Nat.lt_two_pow_self (n := L))
    push_cast at h
    rw [hA]; exact h
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have h2 : (2 : ℝ) ^ (L + 1) = 2 * A := by rw [pow_succ, mul_comm]
  have h16 : (2 : ℝ) ^ (4 * (L + 1)) = 16 * A ^ 4 := by
    rw [show 4 * (L + 1) = 4 * L + 4 by ring, pow_add, pow_mul', ← hA]; norm_num; ring
  have hsig : (((2 * L + 4) * (3 + 8 * L + 2 * L ^ 2 + 2 * 4 ^ L) : ℕ) : ℝ) ≤ 60 * A ^ 3 := by
    push_cast
    rw [show ((4 : ℝ)) ^ L = A ^ 2 by rw [hA, ← pow_mul, mul_comm, pow_mul]; norm_num]
    have e1 : 2 * (L : ℝ) + 4 ≤ 4 * A := by linarith
    have e2 : 3 + 8 * (L : ℝ) + 2 * (L : ℝ) ^ 2 + 2 * A ^ 2 ≤ 15 * A ^ 2 := by nlinarith
    calc (2 * (L : ℝ) + 4) * (3 + 8 * L + 2 * L ^ 2 + 2 * A ^ 2) ≤ (4 * A) * (15 * A ^ 2) := by
          apply mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = 60 * A ^ 3 := by ring
  rw [h2, h16]
  have hpos : (0 : ℝ) ≤ 3 + 2 * A * (2 * (L : ℝ) ^ 3 + 24 * (L : ℝ) ^ 2) := by positivity
  calc 1 + (((2 * L + 4) * (3 + 8 * L + 2 * L ^ 2 + 2 * 4 ^ L) : ℕ) : ℝ) *
        (3 + 2 * A * (2 * (L : ℝ) ^ 3 + 24 * (L : ℝ) ^ 2))
      ≤ 1 + 60 * A ^ 3 * (3 + 2 * A * (2 * (L : ℝ) ^ 3 + 24 * (L : ℝ) ^ 2)) := by
        gcongr
    _ ≤ 300 * ((L : ℝ) + 1) ^ 4 * (16 * A ^ 4) := by
        have hA3 : A ^ 3 ≤ A ^ 4 := pow_le_pow_right₀ hA1 (by norm_num)
        have hA4 : 1 ≤ A ^ 4 := one_le_pow₀ hA1
        have hL4 : 0 ≤ A ^ 4 * (L : ℝ) ^ 4 := by positivity
        have hL1 : 0 ≤ A ^ 4 * (L : ℝ) := by positivity
        have hL3 : 0 ≤ A ^ 4 * (L : ℝ) ^ 3 := by positivity
        have hL2 : 0 ≤ A ^ 4 * (L : ℝ) ^ 2 := by positivity
        nlinarith

/-- The constant of `exists_checks_of_value`. -/
def Cp : ℝ := 300

/-- **An action of value `≥ 1 - ε` in the associated test is near one passing Checks 1–3**
(Propositions I:2267 and I:2283 with Claim I:1480): some finite action passes Checks 1–3 at every
point and has value at least `1 - Cp (Λ + 1)⁴ 2^{4(Λ + 1)} ε`, `Λ = g.ansLen`, `Cp = 300`. -/
theorem exists_checks_of_value (g : TailoredGameData) (σ : FiniteAction (nGen g)) (ε : ℝ)
    (h : 1 - ε ≤ (assocTest g).value σ) :
    ∃ σ' : FiniteAction (nGen g), Checks g σ' ∧
      1 - Cp * ((g.ansLen : ℝ) + 1) ^ 4 * 2 ^ (4 * (g.ansLen + 1)) * ε ≤
        (assocTest g).value σ' := by
  have hτ : 1 - ε ≤ (assocTest g).value (double σ) :=
    h.trans_eq (value_double (assocTest g) σ).symm
  set τ := double σ
  refine ⟨perturbed τ (dblSwapData σ), checks_perturbed τ (dblSwapData σ), ?_⟩
  have h1 := value_perturbed_ge τ (dblSwapData σ) hτ
  have hε : 0 ≤ ε := by
    have hL := lose_le τ hτ
    have hN : (0 : ℝ) < τ.N := by exact_mod_cast τ.N_pos
    have hW : (0 : ℝ) < qwTot g := by exact_mod_cast qwTot_pos g
    have : (0 : ℝ) ≤ lose g τ := Nat.cast_nonneg _
    have : 0 ≤ ε * (τ.N * qwTot g) := by nlinarith
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have h2 := numeric_bound g.ansLen
  unfold sigBound at h1
  unfold Cp
  nlinarith

end MIPRE.Tailored.Sofic

end

/- MIPRE.Tailored.Sofic.ZStrat -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# Z-aligned permutation strategies, without commutation along edges

A *Z-aligned permutation strategy* of a tailored game (paper I, Definition I:2026; paper II,
II:1056) is a `TailoredGameValue.PermStrategy` without its field `commEdges`: one signed
permutation matrix per formal variable, involutions commuting at each vertex, the identity
beyond `ℓ(x)`, and diagonal on the readable variables. Paper I's Proposition I:2279 produces
such a strategy from an action passing Checks 1–3 of the associated test, and the commutation
along edges plays no part there, nor in the value.

* `ZStrat`, `ZStrat.proj`, `ZStrat.value`: the strategy, its Fourier measurements and its value,
  spelled as `PermStrategy`'s.
* `ZStrat.toSync`, `ZStrat.value_toSync`, `ZStrat.value_le_gameValue`: it is a synchronous
  strategy with the same value, so its value bounds the synchronous value from below, as
  `Data/Bridge.lean` shows for `PermStrategy`, whose proof never uses `commEdges`.
* `ZStrat.value_eq_sum_rej`: the value is `∑ μ(x, y) (1 - rej(x, y))`, with `rej(x, y)` the
  probability of a rejected answer pair at `(x, y)`.
* `ZStrat.proj_eq_zero_of_not_wellFormatted`, `ZStrat.proj_mul_proj_of_ne`: malformed answers
  have zero projection, and distinct answers at one vertex orthogonal projections.
-/

namespace MIPRE.Tailored.Sofic

open TailoredGameValue

/-- **A Z-aligned permutation strategy** for a tailored game: `PermStrategy` without the
commutation along edges. -/
structure ZStrat (g : TailoredGameData) where
  /-- The dimension. -/
  m : ℕ
  m_pos : 0 < m
  /-- The observables. -/
  U : Fin (g.nV + 1) → Fin g.ansLen → Matrix (Fin m) (Fin m) ℂ
  signedPerm : ∀ x i, IsSignedPerm (U x i)
  invol : ∀ x i, U x i * U x i = 1
  comm : ∀ x i j, U x i * U x j = U x j * U x i
  pad : ∀ x (i : Fin g.ansLen), g.lenAt x.val ≤ i.val → U x i = 1
  zAligned : ∀ x (i : Fin g.ansLen), i.val < g.lenRAt x.val → (U x i).IsDiag

namespace ZStrat

variable {g : TailoredGameData} (S : ZStrat g)

/-- The measurement at `x`, the Fourier transform of the observables. -/
noncomputable def proj (x : Fin (g.nV + 1)) (a : Fin g.ansLen → Bool) :
    Matrix (Fin S.m) (Fin S.m) ℂ :=
  fourierProj (S.U x) a

/-- The value, spelled as `PermStrategy.value`. -/
noncomputable def value : ℝ :=
  ∑ x, ∑ y, ∑ a, ∑ b,
    g.toGame.μ x y * (if g.toGame.D x y a b then 1 else 0) *
      ((S.proj x a * S.proj y b).trace.re / (S.m : ℝ))

theorem commute_U (x : Fin (g.nV + 1)) (i j : Fin g.ansLen) : Commute (S.U x i) (S.U x j) :=
  S.comm x i j

/-- The observables are self-adjoint. -/
theorem star_U (x : Fin (g.nV + 1)) (i : Fin g.ansLen) : star (S.U x i) = S.U x i :=
  ((S.signedPerm x i).isHermitian (S.invol x i)).eq

/-- The measurements are projective. -/
theorem isPVMIn_proj (x : Fin (g.nV + 1)) : MIPRE.IsPVMIn (S.proj x) :=
  isPVMIn_fourierProj (S.invol x) (S.star_U x) (S.commute_U x)

/-- **A Z-aligned permutation strategy is a synchronous strategy.** -/
noncomputable def toSync : MIPRE.SyncStrategy g.syncGame where
  d := S.m
  d_pos := S.m_pos
  P :=
    { M := S.proj
      selfAdjoint := fun x a => (S.isPVMIn_proj x).star_eq a
      projective := fun x a => (S.isPVMIn_proj x).idem a
      normalized := fun x => (S.isPVMIn_proj x).sum_eq_one }

/-- **It has the same value.** -/
theorem value_toSync : S.toSync.value = S.value := by
  rw [MIPRE.SyncStrategy.value_eq]
  rfl

/-- **The value of a Z-aligned permutation strategy is at most the synchronous value.** -/
theorem value_le_gameValue : S.value ≤ HaltingGameValue.gameValue g.toGame := by
  rw [g.toGame.gameValue_eq_syncValue, ← S.value_toSync]
  exact le_ciSup (MIPRE.SyncStrategy.bddAbove_range_value _) S.toSync

/-! ## Elementary facts about the measurements -/

/-- `P_a` lies in the `(-1)^{a_i}`-eigenspace of `U x i`. -/
theorem U_mul_proj (x : Fin (g.nV + 1)) (i : Fin g.ansLen) (a : Fin g.ansLen → Bool) :
    S.U x i * S.proj x a = bitSign (a i) • S.proj x a :=
  mul_fourierProj (S.invol x) (S.commute_U x) i a

theorem commute_U_proj (x : Fin (g.nV + 1)) (i : Fin g.ansLen) (a : Fin g.ansLen → Bool) :
    Commute (S.U x i) (S.proj x a) :=
  Commute.fourierProj_right (fun j => S.commute_U x i j) a

theorem proj_mul_U (x : Fin (g.nV + 1)) (i : Fin g.ansLen) (a : Fin g.ansLen → Bool) :
    S.proj x a * S.U x i = bitSign (a i) • S.proj x a := by
  rw [← (S.commute_U_proj x i a).eq, S.U_mul_proj]

/-- **Malformed answers have zero projection**: the padded observables are the identity. -/
theorem proj_eq_zero_of_not_wellFormatted (x : Fin (g.nV + 1)) (a : Fin g.ansLen → Bool)
    (h : ¬g.WellFormatted x a) : S.proj x a = 0 := by
  simp only [TailoredGameData.WellFormatted, not_forall, Bool.not_eq_false] at h
  obtain ⟨i, hi, ha⟩ := h
  have h1 := S.U_mul_proj x i a
  rw [S.pad x i hi, one_mul, ha, bitSign_true, neg_one_smul] at h1
  have h2 : (2 : ℂ) • S.proj x a = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h1]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Distinct answers at one vertex have orthogonal projections. -/
theorem proj_mul_proj_of_ne (x : Fin (g.nV + 1)) {a b : Fin g.ansLen → Bool} (h : a ≠ b) :
    S.proj x a * S.proj x b = 0 :=
  (S.isPVMIn_proj x).orthogonal h

theorem star_proj (x : Fin (g.nV + 1)) (a : Fin g.ansLen → Bool) :
    star (S.proj x a) = S.proj x a :=
  (S.isPVMIn_proj x).star_eq a

open Matrix ComplexOrder in
/-- `Tr(P_a Q_b) ≥ 0`. -/
theorem re_trace_proj_mul_proj_nonneg (x y : Fin (g.nV + 1)) (a b : Fin g.ansLen → Bool) :
    0 ≤ (S.proj x a * S.proj y b).trace.re := by
  set P := S.proj x a
  set Q := S.proj y b
  have hP : Pᴴ = P := S.star_proj x a
  have hQ : Qᴴ = Q := S.star_proj y b
  have hPP : P * P = P := (S.isPVMIn_proj x).idem a
  have hQQ : Q * Q = Q := (S.isPVMIn_proj y).idem b
  have h : ((P * Q)ᴴ * (P * Q)).trace = (P * Q).trace := by
    rw [conjTranspose_mul, hP, hQ]
    calc (Q * P * (P * Q)).trace = (Q * ((P * P) * Q)).trace := by simp only [Matrix.mul_assoc]
      _ = ((P * Q) * Q).trace := by rw [hPP, trace_mul_comm]
      _ = (P * Q).trace := by rw [Matrix.mul_assoc, hQQ]
  rw [← h]
  exact (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self (P * Q)).trace_nonneg).1

/-- `∑_{a, b} Tr(P_a Q_b) = m`. -/
theorem sum_trace_proj_mul_proj (x y : Fin (g.nV + 1)) :
    ∑ a, ∑ b, (S.proj x a * S.proj y b).trace = S.m := by
  have h : ∀ a, ∑ b, (S.proj x a * S.proj y b).trace = (S.proj x a).trace := fun a => by
    rw [← Matrix.trace_sum, ← Matrix.mul_sum, (S.isPVMIn_proj y).sum_eq_one, Matrix.mul_one]
  simp_rw [h]
  rw [← Matrix.trace_sum, (S.isPVMIn_proj x).sum_eq_one, Matrix.trace_one, Fintype.card_fin]

/-- The probability of a rejected answer pair at `(x, y)`. -/
noncomputable def rej (x y : Fin (g.nV + 1)) : ℝ :=
  ∑ a, ∑ b, (if g.Accepts x y a b then 0 else 1) *
    ((S.proj x a * S.proj y b).trace.re / (S.m : ℝ))

theorem rej_nonneg (x y : Fin (g.nV + 1)) : 0 ≤ S.rej x y := by
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  refine mul_nonneg (by split_ifs <;> norm_num) ?_
  exact div_nonneg (S.re_trace_proj_mul_proj_nonneg x y a b) (Nat.cast_nonneg _)

/-- **The value as one minus the rejection probability.** -/
theorem value_eq_sum_rej :
    S.value = ∑ x, ∑ y, g.toGame.μ x y * (1 - S.rej x y) := by
  have hm : (S.m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr S.m_pos.ne'
  have hone : ∀ x y : Fin (g.nV + 1),
      ∑ a, ∑ b, (S.proj x a * S.proj y b).trace.re / (S.m : ℝ) = 1 := by
    intro x y
    have h := congrArg Complex.re (S.sum_trace_proj_mul_proj x y)
    simp only [Complex.re_sum, Complex.natCast_re] at h
    simp_rw [← Finset.sum_div, h, div_self hm]
  have hacc : ∀ x y : Fin (g.nV + 1), ∑ a, ∑ b, (if g.toGame.D x y a b then (1 : ℝ) else 0) *
      ((S.proj x a * S.proj y b).trace.re / (S.m : ℝ)) = 1 - S.rej x y := by
    intro x y
    have hsplit : ∑ a, ∑ b, (if g.toGame.D x y a b then (1 : ℝ) else 0) *
        ((S.proj x a * S.proj y b).trace.re / (S.m : ℝ)) + S.rej x y =
        ∑ a, ∑ b, (S.proj x a * S.proj y b).trace.re / (S.m : ℝ) := by
      rw [rej, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hD : g.toGame.D x y a b = decide (g.Accepts x y a b) := rfl
      rw [hD]
      by_cases h : g.Accepts x y a b <;> simp [h]
    linarith [hone x y]
  unfold value
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← hacc x y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

end ZStrat

end MIPRE.Tailored.Sofic

namespace TailoredGameValue.PermStrategy

open MIPRE.Tailored.Sofic

/-- A permutation strategy, forgetting the commutation along edges. -/
def toZStrat {g : TailoredGameData} (S : PermStrategy g) : ZStrat g where
  m := S.m
  m_pos := S.m_pos
  U := S.U
  signedPerm := S.signedPerm
  invol := S.invol
  comm := S.comm
  pad := S.pad
  zAligned := S.zAligned

theorem value_toZStrat {g : TailoredGameData} (S : PermStrategy g) :
    S.toZStrat.value = S.value := rfl

end TailoredGameValue.PermStrategy

end

/- MIPRE.Tailored.Sofic.TraceIdentity -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The trace identity of a Z-aligned permutation strategy

The analytic heart of paper I's Proposition I:2279 and of the completeness of Theorem I:2126,
by a trace identity in place of the paper's Fourier bases and orbit intersections
(`planning/aldous-lyons-track.md`, *A shorter route for the analytic heart*).

For a Z-aligned permutation strategy `S` the readable observables at `x` are `±1` diagonals,
so each basis point `j` carries readable signs `rsgn x j`, and the projection `P_a` vanishes
outside the rows and columns whose readable signs are `a`'s readable part
(`proj_apply_eq_zero_of_row`, `proj_apply_eq_zero_of_col`). Hence, for any set `G` of readable
values and any matrix `X` (`sum_trace_proj_mul_mul_proj`),

`∑_{a, b : (a^R, b^R) ∈ G} Tr(P_a X Q_b) = ∑_{j : (rsgn x j, rsgn y j) ∈ G} X_{jj}`.

A constraint `c` at `(x, y)` gives the matrix `consMat c = (-1)^{c_J} U^α V^β` (or `-1` for a
constraint of the wrong length), and `P_a consMat Q_b = (-1)^{consBit} P_a Q_b`, where
`consBit = false` exactly when `a b 1` satisfies `c` (`proj_mul_consMat_mul_proj`,
`satisfies_iff_consBit`). So the violation of `c` is `P_a (1 - consMat)/2 Q_b`
(`ite_satisfies_smul`), and its probability on a readable class is a sum of diagonal entries.
-/

namespace MIPRE.Tailored.Sofic

open TailoredGameValue

theorem lenAt_le_ansLen_fin (g : TailoredGameData) (x : Fin (g.nV + 1)) :
    g.lenAt x.val ≤ g.ansLen :=
  Finset.le_sup (f := fun x : Fin (g.nV + 1) => g.lenAt x.val) (Finset.mem_univ x)

theorem lenRAt_le_ansLen (g : TailoredGameData) (x : Fin (g.nV + 1)) :
    g.lenRAt x.val ≤ g.ansLen :=
  (Nat.le_add_right _ _).trans (lenAt_le_ansLen_fin g x)

/-! ## Readable signs -/

namespace ZStrat

variable {g : TailoredGameData} (S : ZStrat g)

/-- The sign bit (`true` for `-1`) of the observable `U x i` at the basis point `j`, read on
the diagonal. -/
noncomputable def rbit (x : Fin (g.nV + 1)) (i : ℕ) (j : Fin S.m) : Bool :=
  if h : i < g.ansLen then decide (S.U x ⟨i, h⟩ j j = -1) else false

/-- The readable signs at `x` of the basis point `j`. -/
noncomputable def rsgn (x : Fin (g.nV + 1)) (j : Fin S.m) : List Bool :=
  (List.range (g.lenRAt x.val)).map fun i => S.rbit x i j

/-- A readable observable is the diagonal of its sign bits. -/
theorem U_eq_diagonal (x : Fin (g.nV + 1)) (i : Fin g.ansLen) (hi : i.val < g.lenRAt x.val) :
    S.U x i = Matrix.diagonal fun j => bitSign (S.rbit x i j) := by
  obtain ⟨σ, s, h⟩ := S.signedPerm x i
  have hd := S.zAligned x i hi
  rw [h, isDiag_signedPermMatrix_iff] at hd
  subst hd
  rw [h, signedPermMatrix_one]
  congr 1
  funext j
  have hrb : S.rbit x i j = s j := by
    rw [rbit, dif_pos i.isLt, h, signedPermMatrix_one, Matrix.diagonal_apply_eq]
    cases s j <;> norm_num [bitSign]
  rw [hrb]

theorem readable_eq_rsgn_iff (x : Fin (g.nV + 1)) (a : Fin g.ansLen → Bool) (j : Fin S.m) :
    g.readable x a = S.rsgn x j ↔
      ∀ i : Fin g.ansLen, i.val < g.lenRAt x.val → a i = S.rbit x i j := by
  constructor
  · intro h i hi
    have h' := congrArg (fun l : List Bool => l.getD i.val false) h
    simp only [TailoredGameData.readable, rsgn, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi, Option.map_some, Option.getD_some] at h'
    rwa [TailoredGameData.bit, dif_pos i.isLt] at h'
  · intro h
    refine List.map_congr_left fun i hi => ?_
    have hi' : i < g.lenRAt x.val := List.mem_range.mp hi
    have hΛ : i < g.ansLen := hi'.trans_le (lenRAt_le_ansLen g x)
    rw [TailoredGameData.bit, dif_pos hΛ]
    exact h ⟨i, hΛ⟩ hi'

/-- **`P_a` vanishes on the rows whose readable signs are not `a`'s.** -/
theorem proj_apply_eq_zero_of_row (x : Fin (g.nV + 1)) (a : Fin g.ansLen → Bool) (j k : Fin S.m)
    (h : g.readable x a ≠ S.rsgn x j) : S.proj x a j k = 0 := by
  rw [Ne, readable_eq_rsgn_iff] at h
  push Not at h
  obtain ⟨i, hi, hne⟩ := h
  have h1 := congrFun (congrFun (S.U_mul_proj x i a) j) k
  rw [S.U_eq_diagonal x i hi, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul] at h1
  have h2 : (bitSign (S.rbit x i j) - bitSign (a i)) * S.proj x a j k = 0 := by
    rw [sub_mul, h1, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (bitSign_injective (sub_eq_zero.mp h3)).symm hne
  · exact h3

/-- **`P_a` vanishes on the columns whose readable signs are not `a`'s.** -/
theorem proj_apply_eq_zero_of_col (x : Fin (g.nV + 1)) (a : Fin g.ansLen → Bool) (j k : Fin S.m)
    (h : g.readable x a ≠ S.rsgn x k) : S.proj x a j k = 0 := by
  rw [Ne, readable_eq_rsgn_iff] at h
  push Not at h
  obtain ⟨i, hi, hne⟩ := h
  have h1 := congrFun (congrFun (S.proj_mul_U x i a) j) k
  rw [S.U_eq_diagonal x i hi, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul] at h1
  have h2 : S.proj x a j k * (bitSign (S.rbit x i k) - bitSign (a i)) = 0 := by
    rw [mul_sub, h1, mul_comm, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact h3
  · exact absurd (bitSign_injective (sub_eq_zero.mp h3)).symm hne

/-! ## The trace identity -/

/-- **The trace identity**: for a set `G` of readable values and any matrix `X`,
`∑_{a, b : (a^R, b^R) ∈ G} Tr(P_a X Q_b) = ∑_{j : (rsgn x j, rsgn y j) ∈ G} X_{jj}`. -/
theorem sum_trace_proj_mul_mul_proj (x y : Fin (g.nV + 1)) (G : List Bool → Prop)
    [DecidablePred G] (X : Matrix (Fin S.m) (Fin S.m) ℂ) :
    ∑ a, ∑ b, (if G (g.readable x a ++ g.readable y b) then
        (S.proj x a * X * S.proj y b).trace else 0) =
      ∑ j, if G (S.rsgn x j ++ S.rsgn y j) then X j j else 0 := by
  -- move `Q_b` to the front
  have h1 : ∀ a b, (S.proj x a * X * S.proj y b).trace =
      ∑ j, ∑ k, (S.proj y b * S.proj x a) j k * X k j := by
    intro a b
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply]
  -- the readable class of a nonzero entry of `Q_b P_a`
  have h2 : ∀ a b j k, (if G (g.readable x a ++ g.readable y b) then
      (S.proj y b * S.proj x a) j k * X k j else 0) =
      if G (S.rsgn x k ++ S.rsgn y j) then (S.proj y b * S.proj x a) j k * X k j else 0 := by
    intro a b j k
    by_cases hb : g.readable y b = S.rsgn y j
    · by_cases ha : g.readable x a = S.rsgn x k
      · rw [ha, hb]
      · have : (S.proj y b * S.proj x a) j k = 0 := by
          rw [Matrix.mul_apply]
          exact Finset.sum_eq_zero fun l _ => by
            rw [S.proj_apply_eq_zero_of_col x a l k ha, mul_zero]
        simp [this]
    · have : (S.proj y b * S.proj x a) j k = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun l _ => by
          rw [S.proj_apply_eq_zero_of_row y b j l hb, zero_mul]
      simp [this]
  have h3 : ∀ j k, ∑ a, ∑ b, (S.proj y b * S.proj x a) j k = (1 : Matrix (Fin S.m) (Fin S.m) ℂ) j k := by
    intro j k
    rw [← (S.isPVMIn_proj y).sum_eq_one, ← Matrix.mul_one (∑ b, S.proj y b),
      ← (S.isPVMIn_proj x).sum_eq_one, Matrix.sum_mul, Matrix.sum_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_apply]
  calc ∑ a, ∑ b, (if G (g.readable x a ++ g.readable y b) then
        (S.proj x a * X * S.proj y b).trace else 0)
      = ∑ a, ∑ b, ∑ j, ∑ k, (if G (g.readable x a ++ g.readable y b) then
          (S.proj y b * S.proj x a) j k * X k j else 0) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [h1]
        split_ifs <;> simp
    _ = ∑ j, ∑ k, (if G (S.rsgn x k ++ S.rsgn y j) then
          (∑ a, ∑ b, (S.proj y b * S.proj x a) j k) * X k j else 0) := by
        simp_rw [h2]
        have h4 : ∀ j k, (if G (S.rsgn x k ++ S.rsgn y j) then
            (∑ a, ∑ b, (S.proj y b * S.proj x a) j k) * X k j else 0) =
            ∑ a, ∑ b, (if G (S.rsgn x k ++ S.rsgn y j) then
              (S.proj y b * S.proj x a) j k * X k j else 0) := by
          intro j k
          split_ifs <;> simp [Finset.sum_mul]
        simp_rw [h4]
        calc _ = ∑ a, ∑ j, ∑ b, ∑ k, (if G (S.rsgn x k ++ S.rsgn y j) then
              (S.proj y b * S.proj x a) j k * X k j else 0) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ j, ∑ a, ∑ b, ∑ k, (if G (S.rsgn x k ++ S.rsgn y j) then
              (S.proj y b * S.proj x a) j k * X k j else 0) := Finset.sum_comm
          _ = ∑ j, ∑ a, ∑ k, ∑ b, (if G (S.rsgn x k ++ S.rsgn y j) then
              (S.proj y b * S.proj x a) j k * X k j else 0) :=
              Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j, if G (S.rsgn x j ++ S.rsgn y j) then X j j else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [h3]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk
          simp [Matrix.one_apply_ne' hk]
        · simp

end ZStrat

/-! ## Constraints -/

section Constraints

variable (g : TailoredGameData) (x y : Fin (g.nV + 1))

/-- The coefficients of a constraint on the variables at `x`. -/
def coefX (c : List Bool) : Fin g.ansLen → Bool :=
  fun i => decide (i.val < g.lenAt x.val) && c.getD i.val false

/-- The coefficients of a constraint on the variables at `y`. -/
def coefY (c : List Bool) : Fin g.ansLen → Bool :=
  fun i => decide (i.val < g.lenAt y.val) && c.getD (g.lenAt x.val + i.val) false

/-- The coefficient of a constraint on `J`. -/
def coefJ (c : List Bool) : Bool := c.getD (g.lenAt x.val + g.lenAt y.val) false

/-- The bit `⟨c, a b 1⟩` over `F₂`, `true` for a constraint of the wrong length, which is
never satisfied. -/
def consBit (c : List Bool) (a b : Fin g.ansLen → Bool) : Bool :=
  if c.length = g.lenAt x.val + g.lenAt y.val + 1 then
    xor (xor (coefJ g x y c) (dotBit (coefX g x c) a)) (dotBit (coefY g x y c) b)
  else true

variable {g}

theorem bitSign_eq_one_iff (b : Bool) : bitSign b = 1 ↔ b = false := by
  cases b <;> norm_num [bitSign]

theorem bitSign_dotBit {k : ℕ} (α a : Fin k → Bool) :
    bitSign (dotBit α a) = ∏ i, bitSign (α i && a i) := by
  induction k with
  | zero => simp
  | succ k ih => rw [dotBit_succ, bitSign_xor, ih, Fin.prod_univ_succ]

theorem neg_one_pow_count_zipWith (c v : List Bool) (h : c.length = v.length) :
    (-1 : ℂ) ^ (List.zipWith (· && ·) c v).count true =
      ∏ i ∈ Finset.range c.length, bitSign (c.getD i false && v.getD i false) := by
  induction c generalizing v with
  | nil => simp
  | cons b c ih =>
    cases v with
    | nil => simp at h
    | cons u v =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      rw [List.zipWith_cons_cons, List.count_cons, pow_add, ih v h, List.length_cons,
        Finset.prod_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      congr 1
      cases b <;> cases u <;> simp [bitSign]

theorem bitSign_dotBit_coefX (c : List Bool) (a : Fin g.ansLen → Bool) :
    bitSign (dotBit (coefX g x c) a) =
      ∏ i ∈ Finset.range (g.lenAt x.val),
        bitSign (c.getD i false && TailoredGameData.bit a i) := by
  set F : ℕ → ℂ := fun i =>
    bitSign ((decide (i < g.lenAt x.val) && c.getD i false) && TailoredGameData.bit a i)
  have hF : ∀ i : Fin g.ansLen, bitSign (coefX g x c i && a i) = F i.val := fun i => by
    simp only [F, coefX, TailoredGameData.bit, dif_pos i.isLt]
  rw [bitSign_dotBit, Finset.prod_congr rfl fun i _ => hF i, Fin.prod_univ_eq_prod_range F]
  have hle := lenAt_le_ansLen_fin g x
  rw [← Finset.prod_subset (fun i hi => Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hle))
    (fun i _ hi => by simp [F, Finset.mem_range.not.mp hi])]
  refine Finset.prod_congr rfl fun i hi => ?_
  simp only [F, decide_eq_true (Finset.mem_range.mp hi), Bool.true_and]

theorem bitSign_dotBit_coefY (c : List Bool) (b : Fin g.ansLen → Bool) :
    bitSign (dotBit (coefY g x y c) b) =
      ∏ i ∈ Finset.range (g.lenAt y.val),
        bitSign (c.getD (g.lenAt x.val + i) false && TailoredGameData.bit b i) := by
  set F : ℕ → ℂ := fun i => bitSign ((decide (i < g.lenAt y.val) &&
    c.getD (g.lenAt x.val + i) false) && TailoredGameData.bit b i)
  have hF : ∀ i : Fin g.ansLen, bitSign (coefY g x y c i && b i) = F i.val := fun i => by
    simp only [F, coefY, TailoredGameData.bit, dif_pos i.isLt]
  rw [bitSign_dotBit, Finset.prod_congr rfl fun i _ => hF i, Fin.prod_univ_eq_prod_range F]
  have hle := lenAt_le_ansLen_fin g y
  rw [← Finset.prod_subset (fun i hi => Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hle))
    (fun i _ hi => by simp [F, Finset.mem_range.not.mp hi])]
  refine Finset.prod_congr rfl fun i hi => ?_
  simp only [F, decide_eq_true (Finset.mem_range.mp hi), Bool.true_and]

theorem length_full (z : Fin (g.nV + 1)) (a : Fin g.ansLen → Bool) :
    (g.full z a).length = g.lenAt z.val := by
  simp [TailoredGameData.full]

theorem getD_full (z : Fin (g.nV + 1)) (a : Fin g.ansLen → Bool) {i : ℕ}
    (hi : i < g.lenAt z.val) : (g.full z a).getD i false = TailoredGameData.bit a i := by
  simp [TailoredGameData.full, List.getD_eq_getElem?_getD, List.getElem?_range hi]

theorem getD_vec_left (a b : Fin g.ansLen → Bool) {i : ℕ} (hi : i < g.lenAt x.val) :
    (g.full x a ++ g.full y b ++ [true]).getD i false = TailoredGameData.bit a i := by
  rw [← getD_full x a hi, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.append_assoc, List.getElem?_append_left (by rw [length_full]; exact hi)]

theorem getD_vec_mid (a b : Fin g.ansLen → Bool) {i : ℕ} (hi : i < g.lenAt y.val) :
    (g.full x a ++ g.full y b ++ [true]).getD (g.lenAt x.val + i) false =
      TailoredGameData.bit b i := by
  rw [← getD_full y b hi, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.append_assoc, List.getElem?_append_right (by rw [length_full]; omega),
    length_full, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [length_full]; exact hi)]

theorem getD_vec_last (a b : Fin g.ansLen → Bool) :
    (g.full x a ++ g.full y b ++ [true]).getD (g.lenAt x.val + g.lenAt y.val) false = true := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [length_full])]
  simp [length_full]

/-- **A constraint is satisfied exactly when its bit vanishes.** -/
theorem satisfies_iff_consBit (c : List Bool) (a b : Fin g.ansLen → Bool) :
    TailoredGameData.Satisfies c (g.full x a ++ g.full y b ++ [true]) ↔
      consBit g x y c a b = false := by
  unfold TailoredGameData.Satisfies consBit
  have hv : (g.full x a ++ g.full y b ++ [true]).length = g.lenAt x.val + g.lenAt y.val + 1 := by
    simp [length_full, Nat.add_assoc]
  rw [hv]
  by_cases hc : c.length = g.lenAt x.val + g.lenAt y.val + 1
  · rw [if_pos hc, ← neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1),
      neg_one_pow_count_zipWith _ _ (hc.trans hv.symm), hc, Finset.prod_range_succ,
      Finset.prod_range_add, ← bitSign_eq_one_iff, bitSign_xor, bitSign_xor,
      bitSign_dotBit_coefX, bitSign_dotBit_coefY]
    have e1 : ∀ i ∈ Finset.range (g.lenAt x.val),
        bitSign (c.getD i false && (g.full x a ++ g.full y b ++ [true]).getD i false) =
          bitSign (c.getD i false && TailoredGameData.bit a i) := fun i hi => by
      rw [getD_vec_left x y a b (Finset.mem_range.mp hi)]
    have e2 : ∀ i ∈ Finset.range (g.lenAt y.val),
        bitSign (c.getD (g.lenAt x.val + i) false &&
          (g.full x a ++ g.full y b ++ [true]).getD (g.lenAt x.val + i) false) =
          bitSign (c.getD (g.lenAt x.val + i) false && TailoredGameData.bit b i) := fun i hi => by
      rw [getD_vec_mid x y a b (Finset.mem_range.mp hi)]
    have e3 := getD_vec_last x y a b
    rw [Finset.prod_congr rfl e1, Finset.prod_congr rfl e2, e3, Bool.and_true, coefJ]
    simp only [true_and]
    constructor <;> intro h <;> linear_combination h
  · rw [if_neg hc]
    simp only [hc, false_and, Bool.true_eq_false]

end Constraints

namespace ZStrat

variable {g : TailoredGameData} (S : ZStrat g) (x y : Fin (g.nV + 1))

/-- The matrix `(-1)^{c_J} U^α V^β` of a constraint `c` at `(x, y)`, or `-1` for a constraint of
the wrong length. -/
noncomputable def consMat (c : List Bool) : Matrix (Fin S.m) (Fin S.m) ℂ :=
  if c.length = g.lenAt x.val + g.lenAt y.val + 1 then
    bitSign (coefJ g x y c) • (obsChar (S.U x) (coefX g x c) * obsChar (S.U y) (coefY g x y c))
  else -1

/-- `P_a` lies in the `(-1)^{⟨α, a⟩}`-eigenspace of `U^α`, on the right. -/
theorem proj_mul_obsChar (a : Fin g.ansLen → Bool) (α : Fin g.ansLen → Bool) :
    S.proj x a * obsChar (S.U x) α = bitSign (dotBit α a) • S.proj x a := by
  rw [(Commute.obsChar_right (fun i => (S.commute_U_proj x i a).symm) α).eq]
  exact obsChar_mul_fourierProj (S.invol x) (S.commute_U x) α a

/-- **`P_a consMat Q_b = (-1)^{⟨c, a b 1⟩} P_a Q_b`.** -/
theorem proj_mul_consMat_mul_proj (c : List Bool) (a b : Fin g.ansLen → Bool) :
    S.proj x a * S.consMat x y c * S.proj y b =
      bitSign (consBit g x y c a b) • (S.proj x a * S.proj y b) := by
  unfold consMat consBit
  split_ifs with hc
  · have hQ : obsChar (S.U y) (coefY g x y c) * S.proj y b =
        bitSign (dotBit (coefY g x y c) b) • S.proj y b :=
      obsChar_mul_fourierProj (S.invol y) (S.commute_U y) _ b
    calc S.proj x a * (bitSign (coefJ g x y c) • (obsChar (S.U x) (coefX g x c) *
          obsChar (S.U y) (coefY g x y c))) * S.proj y b
        = bitSign (coefJ g x y c) • ((S.proj x a * obsChar (S.U x) (coefX g x c)) *
          (obsChar (S.U y) (coefY g x y c) * S.proj y b)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by
          rw [S.proj_mul_obsChar, hQ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
            bitSign_xor, bitSign_xor]
  · simp [bitSign]

/-- **The violation of a constraint**: `[a b 1 violates c] P_a Q_b = P_a (1 - consMat)/2 Q_b`. -/
theorem ite_satisfies_smul (c : List Bool) (a b : Fin g.ansLen → Bool) :
    (if TailoredGameData.Satisfies c (g.full x a ++ g.full y b ++ [true]) then (0 : ℂ) else 1) •
        (S.proj x a * S.proj y b) =
      S.proj x a * ((1 / 2 : ℂ) • (1 - S.consMat x y c)) * S.proj y b := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    S.proj_mul_consMat_mul_proj]
  cases h : consBit g x y c a b
  · rw [if_pos ((satisfies_iff_consBit x y c a b).mpr h)]
    simp
  · rw [if_neg (fun h' => by rw [(satisfies_iff_consBit x y c a b).mp h'] at h; cases h)]
    simp only [bitSign_true, one_smul, neg_one_smul, sub_neg_eq_add]
    rw [← two_smul ℂ, smul_smul]
    norm_num

end ZStrat

end MIPRE.Tailored.Sofic

end

/- MIPRE.Tailored.Sofic.Passes -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Passing a challenge of the associated test, under Checks 1–3

For an action `σ` passing Checks 1–3 (`Checks g σ`), the decision of the challenge at `(x, y)`
of `assocTest g` reduces to Check 4: the point `p` passes exactly when every constraint word
whose readable part is the readable value `rdv σ x y p` of `p` fixes `p` (`passes_iff`). The
fixed literals then always hold (`fixedLits_holds`), and the readable literal of a readable
variable holds for exactly one of its two words (`inStab_readWord_iff`).

Also: the value of the test as a `μ`-weighted average of pass probabilities (`value_eq_sum`), and
the number of distinct constraint words (`length_consWords_le'`).
-/

namespace MIPRE.Tailored.Sofic

open SubgroupTestValue TailoredGameValue

/-! ## Words as permutations -/

section WordPerm

variable {n : ℕ} (σ : FiniteAction n)

@[simp] theorem wordPerm_nil : σ.wordPerm [] = 1 := rfl

@[simp] theorem wordPerm_append (u v : Word) : σ.wordPerm (u ++ v) = σ.wordPerm u * σ.wordPerm v := by
  simp [FiniteAction.wordPerm]

@[simp] theorem wordPerm_cons (l : Letter) (u : Word) :
    σ.wordPerm (l :: u) = σ.letterPerm l * σ.wordPerm u := by
  simp [FiniteAction.wordPerm]

theorem letterPerm_eq (k : ℕ) (b : Bool) :
    σ.letterPerm (k, b) = if b then (genPerm σ k)⁻¹ else genPerm σ k := by
  unfold genPerm FiniteAction.letterPerm
  by_cases hk : k < n
  · simp only [hk, dite_true]
    cases b <;> simp
  · simp [hk]

@[simp] theorem wordPerm_genW_of_passes (k : ℕ) : σ.wordPerm (genW k) = genPerm σ k := by
  simp [genW, letterPerm_eq]

theorem wordPerm_invW' (u : Word) : σ.wordPerm (invW u) = (σ.wordPerm u)⁻¹ := by
  induction u with
  | nil => simp [invW]
  | cons l u ih =>
    have : invW (l :: u) = invW u ++ [(l.1, !l.2)] := by simp [invW]
    rw [this, wordPerm_append, ih, wordPerm_cons σ l u, mul_inv_rev]
    congr 1
    obtain ⟨k, b⟩ := l
    simp only [wordPerm_cons, wordPerm_nil, mul_one, letterPerm_eq]
    cases b <;> simp

theorem wordPerm_commW' (u v : Word) :
    σ.wordPerm (commW u v) =
      σ.wordPerm u * σ.wordPerm v * (σ.wordPerm u)⁻¹ * (σ.wordPerm v)⁻¹ := by
  simp [commW, wordPerm_invW', mul_assoc]

theorem wordPerm_commW_of_commute {u v : Word}
    (h : σ.wordPerm u * σ.wordPerm v = σ.wordPerm v * σ.wordPerm u) :
    σ.wordPerm (commW u v) = 1 := by
  rw [wordPerm_commW', h]
  group

end WordPerm

/-! ## The fixed and readable literals under Checks 1–3 -/

variable {g : TailoredGameData} {σ : FiniteAction (nGen g)}

@[simp] theorem wordPerm_wJ : σ.wordPerm wJ = genPerm σ genJ := wordPerm_genW_of_passes σ _

@[simp] theorem wordPerm_wX (x i : ℕ) : σ.wordPerm (wX g x i) = genPerm σ (genX g x i) :=
  wordPerm_genW_of_passes σ _

theorem mem_varsAt {x : ℕ} {X : Word} :
    X ∈ varsAt g x ↔ ∃ i < g.lenAt x, X = wX g x i := by
  simp [varsAt, List.mem_map, List.mem_range, eq_comm]

/-- **The fixed literals hold** (Checks 1 and 2). -/
theorem fixedLits_holds (hσ : Checks g σ) {x y : ℕ} (hx : x < g.nV + 1) (hy : y < g.nV + 1)
    (p : Fin σ.N) {wb : Word × Bool} (hwb : wb ∈ fixedLits g x y) :
    decide (σ.InStab p wb.1) = wb.2 := by
  have hvar : ∀ X ∈ varsAt g x ++ varsAt g y, ∃ z i, z < g.nV + 1 ∧ i < g.lenAt z ∧
      X = wX g z i := by
    intro X hX
    rcases List.mem_append.mp hX with h | h
    · obtain ⟨i, hi, rfl⟩ := mem_varsAt.mp h; exact ⟨x, i, hx, hi, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := mem_varsAt.mp h; exact ⟨y, i, hy, hi, rfl⟩
  have hfix : ∀ w : Word, σ.wordPerm w = 1 → decide (σ.InStab p w) = true := fun w hw => by
    simp [FiniteAction.InStab, hw]
  have hcomm : ∀ z, z < g.nV + 1 → ∀ X ∈ varsAt g z, ∀ X' ∈ varsAt g z,
      decide (σ.InStab p (commW X X')) = true := by
    intro z hz X hX X' hX'
    obtain ⟨i, hi, rfl⟩ := mem_varsAt.mp hX
    obtain ⟨i', hi', rfl⟩ := mem_varsAt.mp hX'
    exact hfix _ (wordPerm_commW_of_commute σ (by simpa using hσ.X_comm z i i' hz hi hi'))
  unfold fixedLits at hwb
  simp only [List.mem_append] at hwb
  rcases hwb with (((h | h) | h) | h) | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · simpa [FiniteAction.InStab] using hσ.J_free p
    · simp [FiniteAction.InStab, hσ.J_invol p]
  · obtain ⟨X, hX, rfl⟩ := List.mem_map.mp h
    obtain ⟨z, i, hz, hi, rfl⟩ := hvar X hX
    exact hfix _ (wordPerm_commW_of_commute σ (by simpa using hσ.J_comm z i hz hi))
  · obtain ⟨X, hX, rfl⟩ := List.mem_map.mp h
    obtain ⟨z, i, hz, hi, rfl⟩ := hvar X hX
    simp [FiniteAction.InStab, hσ.X_invol z i hz hi p]
  · obtain ⟨X, hX, h'⟩ := List.mem_flatMap.mp h
    obtain ⟨X', hX', rfl⟩ := List.mem_map.mp h'
    exact hcomm x hx X hX X' hX'
  · obtain ⟨X, hX, h'⟩ := List.mem_flatMap.mp h
    obtain ⟨X', hX', rfl⟩ := List.mem_map.mp h'
    exact hcomm y hy X hX X' hX'

theorem mem_readVars {x y : ℕ} {X : Word} (hX : X ∈ readVars g x y) :
    ∃ z i, (z = x ∨ z = y) ∧ i < g.lenRAt z ∧ X = wX g z i := by
  simp only [readVars, List.mem_append, List.mem_map, List.mem_range] at hX
  rcases hX with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact ⟨x, i, Or.inl rfl, hi, rfl⟩
  · exact ⟨y, i, Or.inr rfl, hi, rfl⟩

theorem length_readVars (x y : ℕ) :
    (readVars g x y).length = g.lenRAt x + g.lenRAt y := by
  simp [readVars]

/-- The readable value of a point at `(x, y)`: for each readable variable, whether it moves the
point. -/
def rdv (σ : FiniteAction (nGen g)) (x y : ℕ) (p : Fin σ.N) : List Bool :=
  (readVars g x y).map fun X => decide (σ.wordPerm X p ≠ p)

theorem length_rdv (x y : ℕ) (p : Fin σ.N) :
    (rdv σ x y p).length = g.lenRAt x + g.lenRAt y := by
  simp [rdv, length_readVars]

theorem flatMap_pair_length {α β : Type*} (l : List α) (f h : α → β) :
    (l.flatMap fun a => [f a, h a]).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]; ring

theorem flatMap_pair_getElem {α β : Type*} (l : List α) (f h : α → β) (t : ℕ) (b : Bool)
    (ht : t < l.length) (hlt : 2 * t + (if b then 1 else 0) < (l.flatMap fun a => [f a, h a]).length) :
    (l.flatMap fun a => [f a, h a])[2 * t + (if b then 1 else 0)] =
      if b then h l[t] else f l[t] := by
  induction l generalizing t with
  | nil => simp at ht
  | cons a l ih =>
    cases t with
    | zero => cases b <;> simp [List.flatMap_cons]
    | succ t =>
      have ht' : t < l.length := by simpa using ht
      have hlt' : 2 * t + (if b then 1 else 0) < (l.flatMap fun a => [f a, h a]).length := by
        rw [flatMap_pair_length]; split_ifs <;> omega
      have e : 2 * (t + 1) + (if b then 1 else 0) = 2 * t + (if b then 1 else 0) + 2 := by ring
      simp only [List.flatMap_cons, e]
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Nat.add_sub_cancel,
        List.getElem_cons_succ]
      exact ih t ht' hlt'

theorem length_readWords' (x y : ℕ) :
    (readWords g x y).length = 2 * (g.lenRAt x + g.lenRAt y) := by
  rw [readWords, flatMap_pair_length, length_readVars]

/-- **The readable literal of a readable variable holds for exactly one of its words**: `X` when
`X` fixes the point, `J X` when it moves it (Check 3). -/
theorem inStab_readWord_iff (hσ : Checks g σ) {x y : ℕ} (hx : x < g.nV + 1) (hy : y < g.nV + 1)
    (p : Fin σ.N) (t : ℕ) (ht : t < (readVars g x y).length) (b : Bool)
    (hlt : 2 * t + (if b then 1 else 0) < (readWords g x y).length) :
    σ.InStab p ((readWords g x y)[2 * t + (if b then 1 else 0)]) ↔
      b = (rdv σ x y p)[t]'(by rw [rdv, List.length_map]; exact ht) := by
  simp only [readWords] at hlt ⊢
  rw [flatMap_pair_getElem _ _ _ t b ht hlt]
  simp only [rdv, List.getElem_map]
  obtain ⟨z, i, hz, hi, hX⟩ := mem_readVars (List.getElem_mem ht)
  have hz' : z < g.nV + 1 := by rcases hz with rfl | rfl <;> assumption
  rw [hX]
  have hr := hσ.readable z i hz' hi p
  simp only [FiniteAction.InStab, wordPerm_wX]
  cases b
  · simp
  · simp only [ite_true, wordPerm_append, wordPerm_wX, wordPerm_wJ, Equiv.Perm.mul_apply,
      true_eq_decide_iff]
    rcases hr with h | h
    · rw [h]; simp [hσ.J_free p]
    · rw [h, hσ.J_invol p]
      simpa [eq_comm] using (hσ.J_free p).symm

/-! ## The literals of the words `K` -/

theorem mem_allBits_iff {n : ℕ} {r : List Bool} : r ∈ allBits n ↔ r.length = n := by
  induction n generalizing r with
  | zero => simp [allBits, List.length_eq_zero_iff]
  | succ n ih =>
    simp only [allBits, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨r', hr', rfl | rfl⟩ <;> simp [ih.mp hr']
    · intro h
      cases r with
      | nil => simp at h
      | cons b r' =>
        refine ⟨r', ih.mpr (by simpa using h), ?_⟩
        cases b <;> simp

theorem litHolds_fixed (x y : ℕ) (p : Fin σ.N) (i : ℕ) (hi : i < (fixedLits g x y).length)
    (b : Bool) :
    σ.LitHolds (words g x y) p (i, b) ↔ decide (σ.InStab p ((fixedLits g x y)[i]).1) = b := by
  have hK : i < (words g x y).length := by simp [words]; omega
  have e : (words g x y)[i] = ((fixedLits g x y)[i]).1 := by
    simp only [words]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simpa using hi)]
    simp
  exact ⟨fun ⟨_, h⟩ => by rwa [e] at h, fun h => ⟨hK, by rwa [e]⟩⟩

theorem litHolds_read (x y : ℕ) (p : Fin σ.N) (i : ℕ) (hi : i < (readWords g x y).length)
    (b : Bool) :
    σ.LitHolds (words g x y) p ((fixedLits g x y).length + i, b) ↔
      decide (σ.InStab p ((readWords g x y)[i])) = b := by
  have hK : (fixedLits g x y).length + i < (words g x y).length := by simp [words]; omega
  have e : (words g x y)[(fixedLits g x y).length + i] = (readWords g x y)[i] := by
    simp only [words]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
    simp
  exact ⟨fun ⟨_, h⟩ => by rwa [e] at h, fun h => ⟨hK, by rwa [e]⟩⟩

theorem litHolds_cons (x y : ℕ) (p : Fin σ.N) (i : ℕ) (hi : i < (consWords g x y).length)
    (b : Bool) :
    σ.LitHolds (words g x y) p
        ((fixedLits g x y).length + (readWords g x y).length + i, b) ↔
      decide (σ.InStab p ((consWords g x y)[i])) = b := by
  have hK : (fixedLits g x y).length + (readWords g x y).length + i < (words g x y).length := by
    simp [words]; omega
  have e : (words g x y)[(fixedLits g x y).length + (readWords g x y).length + i] =
      (consWords g x y)[i] := by
    simp only [words]
    rw [List.getElem_append_right (by simp)]
    simp
  exact ⟨fun ⟨_, h⟩ => by rwa [e] at h, fun h => ⟨hK, by rwa [e]⟩⟩

theorem consWord_mem_consWords {x y : ℕ} {e : ℕ × ℕ × List Bool × List Bool}
    (he : e ∈ consAt g x y) : consWord g x y e.2.2.2 ∈ consWords g x y := by
  rw [consWords, List.mem_dedup]
  exact List.mem_map.mpr ⟨e, he, rfl⟩

/-- **Passing a challenge under Checks 1–3 is Check 4**: every constraint word whose readable
part is the point's readable value fixes the point. -/
theorem passes_iff (hσ : Checks g σ) {x y : ℕ} (hx : x < g.nV + 1) (hy : y < g.nV + 1)
    (p : Fin σ.N) :
    σ.Passes (words g x y) (clauses g x y) p ↔
      ∀ e ∈ consAt g x y, e.2.2.1 = rdv σ x y p → σ.InStab p (consWord g x y e.2.2.2) := by
  have hR := length_readVars (g := g) x y
  constructor
  · rintro ⟨c, hc, hlits⟩
    simp only [clauses, List.mem_map] at hc
    obtain ⟨r, hr, rfl⟩ := hc
    have hrlen := mem_allBits_iff.mp hr
    -- the readable literals force `r = rdv p`
    have hrv : r = rdv σ x y p := by
      refine List.ext_getElem (by rw [hrlen, length_rdv]) fun t ht _ => ?_
      have ht' : t < (readVars g x y).length := by rw [hR]; omega
      have hlit := hlits ((fixedLits g x y).length + 2 * t + (if r.getD t false then 1 else 0),
        true) (by
          simp only [clause, List.mem_append, List.mem_map, List.mem_range]
          exact Or.inl (Or.inr ⟨t, ht', rfl⟩))
      have hlt : 2 * t + (if r.getD t false then 1 else 0) < (readWords g x y).length := by
        rw [length_readWords']; split_ifs <;> omega
      rw [Nat.add_assoc, litHolds_read x y p _ hlt, decide_eq_true_iff,
        inStab_readWord_iff hσ hx hy p t ht' _ hlt] at hlit
      rw [← hlit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
    intro e he hre
    have hidx := List.idxOf_lt_length_iff.mpr (consWord_mem_consWords he)
    have hlit := hlits ((fixedLits g x y).length + (readWords g x y).length +
      (consWords g x y).idxOf (consWord g x y e.2.2.2), true) (by
        simp only [clause, List.mem_append, List.mem_map, List.mem_filter]
        exact Or.inr ⟨e, ⟨he, by simp [hre, hrv]⟩, rfl⟩)
    rw [litHolds_cons x y p _ hidx, decide_eq_true_iff, List.getElem_idxOf] at hlit
    exact hlit
  · intro hcons
    refine ⟨clause g x y (rdv σ x y p), ?_, ?_⟩
    · simp only [clauses, List.mem_map]
      exact ⟨_, mem_allBits_iff.mpr (length_rdv x y p), rfl⟩
    intro lit hlit
    simp only [clause, List.mem_append, List.mem_map, List.mem_range, List.mem_filter] at hlit
    rcases hlit with (⟨⟨wb, i⟩, hwi, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨e, ⟨he, hre⟩, rfl⟩
    · have hwi' := List.mem_zipIdx_iff_getElem?.mp hwi
      have hi : i < (fixedLits g x y).length := by
        by_contra h
        rw [List.getElem?_eq_none (by omega)] at hwi'
        cases hwi'
      rw [List.getElem?_eq_getElem hi, Option.some_inj] at hwi'
      simp only
      rw [litHolds_fixed x y p i hi, hwi']
      exact fixedLits_holds hσ hx hy p (hwi' ▸ List.getElem_mem hi)
    · have hlt : 2 * t + (if (rdv σ x y p).getD t false then 1 else 0) <
          (readWords g x y).length := by
        rw [length_readWords', ← hR]; split_ifs <;> omega
      rw [Nat.add_assoc, litHolds_read x y p _ hlt, decide_eq_true_iff,
        inStab_readWord_iff hσ hx hy p t ht _ hlt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [length_rdv, ← hR]; exact ht), Option.getD_some]
    · have hidx := List.idxOf_lt_length_iff.mpr (consWord_mem_consWords he)
      rw [litHolds_cons x y p _ hidx, decide_eq_true_iff, List.getElem_idxOf]
      exact hcons e he (of_decide_eq_true hre)

/-! ## The value of the test -/

theorem list_sum_map_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp

theorem list_sum_map_flatMap {α β M : Type*} [AddCommMonoid M] (l : List α) (F : α → List β)
    (h : β → M) : ((l.flatMap F).map h).sum = (l.map fun a => ((F a).map h).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem list_sum_map_square {β M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ → ℕ → β)
    (h : β → M) :
    (((List.range n).flatMap fun x => (List.range n).map fun y => F x y).map h).sum =
      ∑ x : Fin n, ∑ y : Fin n, h (F x y) := by
  rw [list_sum_map_flatMap, list_sum_map_range]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [List.map_map, list_sum_map_range]
  rfl

/-- **The value of the associated test** is the `μ`-average of the pass probabilities of the
challenges, `μ` being the game's question distribution. -/
theorem value_eq_sum (σ : FiniteAction (nGen g)) :
    (assocTest g).value σ = ∑ x : Fin (g.nV + 1), ∑ y : Fin (g.nV + 1),
      g.toGame.μ x y * σ.passProb (words g x.val y.val) (clauses g x.val y.val) := by
  have hμ : ∀ x y : Fin (g.nV + 1), g.toGame.μ x y =
      if (wts g).totalWeight = 0 then (if x = 0 ∧ y = 0 then 1 else 0)
      else ((wts g).questionWeight x.val y.val : ℝ) / ((wts g).totalWeight : ℝ) := fun _ _ => rfl
  simp only [hμ]
  unfold SubgroupTestData.value SubgroupTestData.totalWeight
  by_cases h : (wts g).totalWeight = 0
  · simp only [assocTest, h, ↓reduceIte, challenge, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Nat.cast_one, div_one, one_mul]
    rw [Finset.sum_eq_single 0 (fun x _ hx => by simp [hx]) (by simp),
      Finset.sum_eq_single 0 (fun y _ hy => by simp [hy]) (by simp)]
    simp
  · simp only [assocTest, h, ↓reduceIte, challenge]
    rw [list_sum_map_square, list_sum_map_square
      (h := fun c : ℕ × List Word × List (List (ℕ × Bool)) => (c.1 : ℕ))]
    have hT : (∑ x : Fin (g.nV + 1), ∑ y : Fin (g.nV + 1), (wts g).questionWeight x.val y.val) =
        (wts g).totalWeight := rfl
    rw [hT, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring

/-! ## Counting the constraint words -/

/-- **There are at most `2^{ℓ(x) + ℓ(y) + 1} + 1` distinct constraint words** at `(x, y)`. -/
theorem length_consWords_le' (x y : ℕ) :
    (consWords g x y).length ≤ 2 ^ (g.lenAt x + g.lenAt y + 1) + 1 := by
  classical
  set n := g.lenAt x + g.lenAt y + 1
  rw [← List.toFinset_card_of_nodup (show (consWords g x y).Nodup from List.nodup_dedup _)]
  have hsub : (consWords g x y).toFinset ⊆ insert wJ
      ((Finset.univ : Finset (Fin n → Bool)).image fun f => consWord g x y (List.ofFn f)) := by
    intro w hw
    rw [List.mem_toFinset, consWords, List.mem_dedup, List.mem_map] at hw
    obtain ⟨e, -, rfl⟩ := hw
    by_cases hc : e.2.2.2.length = n
    · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨fun i => e.2.2.2.getD i.val false,
        Finset.mem_univ _, ?_⟩)
      congr 1
      refine List.ext_getElem (by rw [List.length_ofFn, hc]) fun i _ h2 => ?_
      rw [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
        Option.getD_some]
    · rw [consWord, if_neg hc]
      exact Finset.mem_insert_self _ _
  calc (consWords g x y).toFinset.card
      ≤ (insert wJ ((Finset.univ : Finset (Fin n → Bool)).image
          fun f => consWord g x y (List.ofFn f))).card := Finset.card_le_card hsub
    _ ≤ ((Finset.univ : Finset (Fin n → Bool)).image
          fun f => consWord g x y (List.ofFn f)).card + 1 := Finset.card_insert_le _ _
    _ ≤ (Finset.univ : Finset (Fin n → Bool)).card + 1 := by
        gcongr; exact Finset.card_image_le
    _ = 2 ^ n + 1 := by simp

end MIPRE.Tailored.Sofic

end


