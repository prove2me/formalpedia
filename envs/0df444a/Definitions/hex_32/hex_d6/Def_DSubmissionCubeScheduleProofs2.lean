-- Prove2me | Definitions.hex_32.hex_d6.Def_DSubmissionCubeScheduleProofs2
-- name    : DSubmissionCubeScheduleProofs2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:38:55.102211+00:00
-- url     : https://prove2.me/theorems/32d6c548-1542-5d9d-b6db-6dcdd5ed5e36
-- title:
--   D module Submission.Cube.ScheduleProofs
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_40.hex_8d.Def_DSubmissionCubeSchedule2
import Definitions.hex_bf.hex_2e.Def_DSubmissionCubeAlgebraProofs2
import Definitions.hex_af.hex_9a.Def_DSubmissionCubeCubeZeta2
import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-!
# Proofs of the skeleton statements of `Submission/Cube/Schedule.lean` (edge order part)

Each theorem has exactly the statement of the skeleton theorem in `Cube.Schedule`, under
the name `<name>_proof`: `upEdges_valid`, `downEdges_valid`, `upEdges_up`, `downEdges_up`,
`upEdges_length`, `pathCount_reverse`, `upEdges_rising` (and `downEdges_rising`).

`upEdges_rising` is reduced to `Cube.exists_unique_rising_upPath`
(`Submission/Cube/EdgeOrder.lean`) through `Cube.uniqueRising_upSchedule`
(`Submission/Cube/CubeZeta.lean`): the numeric key `Schedule.key` orders upward edges
exactly like the lexicographic `Cube.upKey`, so the sorted list of `Schedule.upEdges` is
`Cube.upSchedule`, and the `foldl` path count agrees with the sublist path count.
-/

namespace Cube.ScheduleProofs

open Finset

variable {m : ℕ}

/-! ## The numeric key is the lexicographic key -/

lemma below_eq (Y : Finset (Fin m)) (i : Fin m) : Schedule.below m Y i = Cube.below Y i := by
  unfold Schedule.below Cube.below
  congr 1

lemma height_eq (Y : Finset (Fin m)) (i : Fin m) : Schedule.height m Y i = Cube.hKey Y i := by
  unfold Schedule.height Cube.hKey; rw [below_eq]

lemma mask_eq (Y : Finset (Fin m)) : Schedule.mask m Y = Cube.mask Y := rfl

lemma sum_range_two_pow_lt (n : ℕ) : ∑ i ∈ range n, 2 ^ i < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ]; omega

lemma mask_lt (Y : Finset (Fin m)) : Cube.mask Y < 2 ^ m := by
  calc Cube.mask Y ≤ ∑ y : Fin m, 2 ^ (y : ℕ) :=
        Finset.sum_le_sum_of_subset (subset_univ _)
    _ = ∑ i ∈ range m, 2 ^ i := Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) m
    _ < 2 ^ m := sum_range_two_pow_lt m

lemma below_le_card (Y : Finset (Fin m)) (j : ℕ) : Cube.below Y j ≤ Y.card :=
  card_filter_le _ _

lemma hKey_lower (Y : Finset (Fin m)) (i : Fin m) : -(2 * (m : ℤ)) ≤ Cube.hKey Y i := by
  have h1 : Y.card ≤ m := by simpa using card_le_univ Y
  have h2 := i.isLt
  unfold Cube.hKey; omega

lemma radix_lt {u u' r r' B : ℕ} (hr : r < B) (h : u < u') : u * B + r < u' * B + r' := by
  have : (u + 1) * B ≤ u' * B := Nat.mul_le_mul_right _ h
  rw [add_mul, one_mul] at this
  omega

/-- The numeric key is strictly monotone in the lexicographic key. -/
lemma key_lt_of_upKey_lt {Y Y' : Finset (Fin m)} {i i' : Fin m}
    (h : Cube.upKey Y i < Cube.upKey Y' i') : Schedule.key m Y i < Schedule.key m Y' i' := by
  unfold Schedule.key
  rw [height_eq, height_eq, mask_eq, mask_eq]
  have hl := hKey_lower Y i
  have hl' := hKey_lower Y' i'
  have hm := mask_lt Y
  have hi := i.isLt
  have hi' := i'.isLt
  simp only [Cube.upKey, Prod.Lex.toLex_lt_toLex, Cube.pKey] at h
  set a := (Cube.hKey Y i + 2 * m).toNat
  set a' := (Cube.hKey Y' i' + 2 * m).toNat
  have ha : (a : ℤ) = Cube.hKey Y i + 2 * m := Int.toNat_of_nonneg (by omega)
  have ha' : (a' : ℤ) = Cube.hKey Y' i' + 2 * m := Int.toNat_of_nonneg (by omega)
  have hp : (i : ℕ) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hp' : (i' : ℕ) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  rcases h with h | ⟨h1, h | ⟨h2, h | ⟨h3, h⟩⟩⟩
  · have : a * 2 + (i : ℕ) % 2 < a' * 2 + (i' : ℕ) % 2 := by omega
    exact radix_lt hm (radix_lt hi this)
  · have : a * 2 + (i : ℕ) % 2 < a' * 2 + (i' : ℕ) % 2 := by omega
    exact radix_lt hm (radix_lt hi this)
  · have : a * 2 + (i : ℕ) % 2 = a' * 2 + (i' : ℕ) % 2 := by omega
    rw [this]
    exact radix_lt hm (by omega)
  · have : a * 2 + (i : ℕ) % 2 = a' * 2 + (i' : ℕ) % 2 := by omega
    rw [this, show (i : ℕ) = i' from h3]
    omega

/-! ## The sorted pair list is `Cube.upPairList` -/

/-- The pair list sorted by the numeric key, as in `Schedule.upEdges`. -/
noncomputable def keySorted (m : ℕ) : List (Finset (Fin m) × Fin m) :=
  ((univ : Finset (Finset (Fin m) × Fin m)).filter (fun p => p.2 ∉ p.1)).toList.mergeSort
    (fun p q => decide (Schedule.key m p.1 p.2 ≤ Schedule.key m q.1 q.2))

lemma upEdges_eq : Schedule.upEdges m = (keySorted m).map (fun p => ⟨p.1, p.2, true⟩) := rfl

lemma mem_keySorted {p : Finset (Fin m) × Fin m} : p ∈ keySorted m ↔ p.2 ∉ p.1 := by
  rw [keySorted, (List.mergeSort_perm _ _).mem_iff]
  simp

lemma keySorted_eq : keySorted m = upPairList m := by
  have hperm : List.Perm (keySorted m) (upPairList m) := by
    refine (List.mergeSort_perm _ _).trans ?_
    exact (Finset.sort_perm_toList (α := UpPair m)
      (univ.filter (fun e : UpPair m => e.2 ∉ e.1)) (· ≤ ·)).symm
  have hle : (keySorted m).Pairwise
      (fun p q => decide (Schedule.key m p.1 p.2 ≤ Schedule.key m q.1 q.2) = true) :=
    List.pairwise_mergeSort (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
  have hnd : (keySorted m).Nodup := hperm.nodup_iff.2 (Finset.sort_nodup (α := UpPair m) _ _)
  have hlt : (keySorted m).Pairwise (fun p q => Cube.upKey p.1 p.2 < Cube.upKey q.1 q.2) := by
    refine (hle.and hnd).imp ?_
    rintro p q ⟨h1, h2⟩
    simp only [decide_eq_true_eq] at h1
    rcases lt_trichotomy (Cube.upKey p.1 p.2) (Cube.upKey q.1 q.2) with h | h | h
    · exact h
    · exact absurd (Cube.upKey_injective h) h2
    · exact absurd (key_lt_of_upKey_lt h) (not_lt.2 h1)
  refine List.Perm.eq_of_pairwise (le := fun p q : UpPair m => p < q) ?_ hlt
    upPairList_pairwise hperm
  intro a b _ _ h1 h2
  exact absurd (h1.trans h2) (lt_irrefl _)

lemma upEdges_eq_pairs :
    Schedule.upEdges m = (upPairList m).map (fun p : UpPair m => ⟨p.1, p.2, true⟩) := by
  rw [upEdges_eq, keySorted_eq]; rfl

/-! ## Small facts -/

theorem upEdges_valid_proof : ∀ e ∈ Schedule.upEdges m, e.Valid := by
  intro e he
  rw [upEdges_eq, List.mem_map] at he
  obtain ⟨p, hp, rfl⟩ := he
  simpa [Algebra.Edge.Valid] using mem_keySorted.1 hp

theorem upEdges_up_proof : ∀ e ∈ Schedule.upEdges m, e.up = true := by
  intro e he
  rw [upEdges_eq, List.mem_map] at he
  obtain ⟨p, _, rfl⟩ := he
  rfl

theorem downEdges_valid_proof : ∀ e ∈ Schedule.downEdges m, e.Valid := by
  intro e he
  rw [Schedule.downEdges, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  have hup := upEdges_up_proof e' (List.mem_reverse.1 he')
  simp [Schedule.Edge.flip, Algebra.Edge.Valid, Algebra.Edge.dst, hup]

theorem downEdges_up_proof : ∀ e ∈ Schedule.downEdges m, e.up = false := by
  intro e he
  rw [Schedule.downEdges, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  have hup := upEdges_up_proof e' (List.mem_reverse.1 he')
  simp [Schedule.Edge.flip, hup]

theorem upEdges_length_proof : (Schedule.upEdges m).length = m * 2 ^ (m - 1) := by
  rw [upEdges_eq, List.length_map, keySorted, List.length_mergeSort, Finset.length_toList,
    Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  have : ∀ i : Fin m, (∑ Y : Finset (Fin m), if i ∉ Y then 1 else 0) = 2 ^ (m - 1) := by
    intro i
    rw [← Finset.card_filter]
    have : univ.filter (fun Y : Finset (Fin m) => i ∉ Y) = (univ.erase i).powerset := by
      ext Y; simp [subset_erase]
    rw [this, card_powerset, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  simp only [this, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-! ## Path counts -/

/-- `Schedule.Edge.flip` reverses a valid edge. -/
lemma flip_dst {e : Algebra.Edge (Fin m)} (hv : e.Valid) : (Schedule.Edge.flip e).dst = e.src := by
  unfold Algebra.Edge.Valid at hv
  unfold Schedule.Edge.flip Algebra.Edge.dst
  cases h : e.up <;> simp only [h, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
      Bool.not_false] at hv ⊢ <;> first | simp [insert_erase hv] | simp [erase_insert hv]

theorem pathCount_reverse_proof {ι : Type*} [DecidableEq ι] (es : List (Algebra.Edge ι))
    (hv : ∀ e ∈ es, e.Valid) (S T : Finset ι) :
    Algebra.pathCount (es.reverse.map Schedule.Edge.flip) S T = Algebra.pathCount es T S := by
  have flip_dst' : ∀ {e : Algebra.Edge ι}, e.Valid → (Schedule.Edge.flip e).dst = e.src := by
    intro e hv
    unfold Algebra.Edge.Valid at hv
    unfold Schedule.Edge.flip Algebra.Edge.dst
    cases h : e.up <;> simp only [h, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
      Bool.not_false] at hv ⊢ <;> first | simp [insert_erase hv] | simp [erase_insert hv]
  induction es generalizing T with
  | nil => simp [Algebra.pathCount, eq_comm]
  | cons e es ih =>
    have hv' := fun e' h => hv e' (List.mem_cons_of_mem _ h)
    rw [List.reverse_cons, List.map_append, List.map_singleton, Algebra.pathCount_concat,
      Algebra.pathCount_cons, flip_dst' (hv e List.mem_cons_self), ih hv', ih hv']
    rfl

/-- Edge records of `CubeZeta`. -/
def toTriple {ι : Type*} [DecidableEq ι] (e : Algebra.Edge ι) :
    Finset ι × Finset ι × ι := (e.src, e.dst, e.sym)

lemma pathCount_eq_cube (es : List (Algebra.Edge (Fin m))) (S T : Finset (Fin m)) :
    Algebra.pathCount es S T = Cube.pathCount (es.map toTriple) S T := by
  induction es generalizing S with
  | nil => rw [List.map_nil, Cube.pathCount_nil]; rfl
  | cons e es ih =>
    rw [Algebra.pathCount_cons, List.map_cons, Cube.pathCount_cons, ih, ih]
    simp only [toTriple, eq_comm]

lemma upEdges_map_toTriple : (Schedule.upEdges m).map toTriple = upSchedule m := by
  rw [upEdges_eq_pairs, List.map_map, upSchedule]
  rfl

theorem upEdges_rising_proof : Algebra.RisingUp (Schedule.upEdges m) := by
  intro S T
  rw [pathCount_eq_cube, upEdges_map_toTriple]
  split_ifs with h
  · exact pathCount_eq_one upSchedule_nodup (uniqueRising_upSchedule S T h)
  · by_contra h0
    obtain ⟨s, hs, hc⟩ := pathCount_ne_zero_iff.1 h0
    exact h (isChain_up_subset (fun e he => upSchedule_isUpEdge e (hs.subset he)) hc)

theorem downEdges_rising_proof : Algebra.RisingDown (Schedule.downEdges m) := by
  intro S T
  rw [Schedule.downEdges, pathCount_reverse_proof _ upEdges_valid_proof, upEdges_rising_proof T S]

end Cube.ScheduleProofs


