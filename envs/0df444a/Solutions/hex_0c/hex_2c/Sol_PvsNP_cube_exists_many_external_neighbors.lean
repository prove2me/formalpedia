-- Prove2me | solution 1 for PvsNP.cube_exists_many_external_neighbors
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T06:09:29.393278+00:00
-- url     : https://prove2.me/submissions/f5c1fee5-f0f1-4242-9131-7f52089eb3d7

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace PvsNPSimonCubeProof

/-- Flip one Boolean coordinate of a cube vertex. -/
def cubeFlip {n : ℕ} (vertex : Fin n → Bool) (coordinate : Fin n) : Fin n → Bool :=
  Function.update vertex coordinate (!vertex coordinate)

/-- The degree in the subgraph induced by the given finite vertex set. -/
def cubeDegree {n : ℕ} (vertices : Finset (Fin n → Bool)) (vertex : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => cubeFlip vertex i ∈ vertices).card

private def cubeSlice {n : ℕ} (vertices : Finset (Fin (n + 1) → Bool)) (b : Bool) :
    Finset (Fin n → Bool) :=
  Finset.univ.filter fun tail => Fin.cons b tail ∈ vertices

private theorem mem_cubeSlice {n : ℕ} (vertices : Finset (Fin (n + 1) → Bool))
    (b : Bool) (tail : Fin n → Bool) :
    tail ∈ cubeSlice vertices b ↔ Fin.cons b tail ∈ vertices := by
  simp [cubeSlice]

private theorem cubeFlip_cons_zero {n : ℕ} (b : Bool) (tail : Fin n → Bool) :
    cubeFlip (Fin.cons b tail) 0 = Fin.cons (!b) tail := by
  simp [cubeFlip, Fin.cons_zero]

private theorem cubeFlip_cons_succ {n : ℕ} (b : Bool) (tail : Fin n → Bool) (i : Fin n) :
    cubeFlip (Fin.cons b tail) i.succ = Fin.cons b (cubeFlip tail i) := by
  funext j
  cases j using Fin.cases with
  | zero => simp [cubeFlip, Function.update_of_ne (Fin.succ_ne_zero i).symm]
  | succ j =>
    by_cases same : j = i
    · subst j
      simp [cubeFlip, Fin.cons_succ]
    · simp [cubeFlip, Fin.cons_succ, same]

private theorem cubeDegree_cons {n : ℕ} (vertices : Finset (Fin (n + 1) → Bool))
    (b : Bool) (tail : Fin n → Bool) :
    cubeDegree vertices (Fin.cons b tail) = cubeDegree (cubeSlice vertices b) tail +
      (if Fin.cons (!b) tail ∈ vertices then 1 else 0) := by
  unfold cubeDegree
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Fin.sum_univ_succ, add_comm]
  simp only [cubeFlip_cons_zero, cubeFlip_cons_succ, mem_cubeSlice]

private theorem cubeSlice_cards {n : ℕ} (vertices : Finset (Fin (n + 1) → Bool)) :
    vertices.card = (cubeSlice vertices false).card + (cubeSlice vertices true).card := by
  let putFalse : (Fin n → Bool) → (Fin (n + 1) → Bool) := fun tail => Fin.cons false tail
  let putTrue : (Fin n → Bool) → (Fin (n + 1) → Bool) := fun tail => Fin.cons true tail
  let left := (cubeSlice vertices false).image putFalse
  let right := (cubeSlice vertices true).image putTrue
  have disjoint : Disjoint left right := by
    refine Finset.disjoint_left.mpr ?_
    intro x hl hr
    obtain ⟨a, _, leftEq⟩ := Finset.mem_image.mp hl
    obtain ⟨b, _, rightEq⟩ := Finset.mem_image.mp hr
    have firstEq := congrFun (leftEq.trans rightEq.symm) (0 : Fin (n + 1))
    simp only [putFalse, putTrue, Fin.cons_zero] at firstEq
    contradiction
  have cover : left ∪ right = vertices := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hl | hr
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
        exact (mem_cubeSlice vertices false a).mp ha
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hr
        exact (mem_cubeSlice vertices true b).mp hb
    · intro hx
      have restore := Fin.cons_self_tail x
      cases first : x 0
      · rw [first] at restore
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨Fin.tail x, (mem_cubeSlice vertices false _).mpr (restore.symm ▸ hx), restore⟩)
      · rw [first] at restore
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨Fin.tail x, (mem_cubeSlice vertices true _).mpr (restore.symm ▸ hx), restore⟩)
  calc
    vertices.card = (left ∪ right).card := congrArg Finset.card cover.symm
    _ = left.card + right.card := Finset.card_union_of_disjoint disjoint
    _ = (cubeSlice vertices false).card + (cubeSlice vertices true).card := by
      change ((cubeSlice vertices false).image putFalse).card +
        ((cubeSlice vertices true).image putTrue).card = _
      have leftInj : Function.Injective putFalse := by
        intro a b eq
        funext i
        simpa [putFalse, Fin.cons_succ] using congrFun eq i.succ
      have rightInj : Function.Injective putTrue := by
        intro a b eq
        funext i
        simpa [putTrue, Fin.cons_succ] using congrFun eq i.succ
      rw [Finset.card_image_of_injective _ leftInj, Finset.card_image_of_injective _ rightInj]

/-- Simon's hypercube lemma. A nonempty induced subgraph of the Boolean cube
with minimum degree at least d contains at least 2^d vertices. -/
theorem cube_card_lower_of_min_degree (n d : ℕ) (vertices : Finset (Fin n → Bool))
    (nonempty : vertices.Nonempty) (minimum : ∀ x ∈ vertices, d ≤ cubeDegree vertices x) :
    2 ^ d ≤ vertices.card := by
  induction n generalizing d with
  | zero =>
    obtain ⟨x, hx⟩ := nonempty
    have hz : d = 0 := by
      have h := minimum x hx
      simpa [cubeDegree] using h
    simpa [hz] using Finset.card_pos.mpr (show vertices.Nonempty from ⟨x, hx⟩)
  | succ n ih =>
    have count := cubeSlice_cards vertices
    have single (b : Bool) (live : (cubeSlice vertices b).Nonempty)
        (other : ¬(cubeSlice vertices (!b)).Nonempty) :
        2 ^ d ≤ (cubeSlice vertices b).card := by
      apply ih d _ live
      intro tail present
      have h := minimum (Fin.cons b tail) ((mem_cubeSlice vertices b tail).mp present)
      have absent : Fin.cons (!b) tail ∉ vertices :=
        fun hit => other ⟨tail, (mem_cubeSlice vertices (!b) tail).mpr hit⟩
      simpa [cubeDegree_cons, absent] using h
    by_cases liveFalse : (cubeSlice vertices false).Nonempty
    · by_cases liveTrue : (cubeSlice vertices true).Nonempty
      · cases d with
        | zero => simpa using Finset.card_pos.mpr nonempty
        | succ d =>
          have inside (b : Bool) (live : (cubeSlice vertices b).Nonempty) :
              2 ^ d ≤ (cubeSlice vertices b).card := by
            apply ih d _ live
            intro tail present
            have h := minimum (Fin.cons b tail) ((mem_cubeSlice vertices b tail).mp present)
            rw [cubeDegree_cons] at h
            split at h <;> omega
          rw [pow_succ, count]
          have left := inside false liveFalse
          have right := inside true liveTrue
          omega
      · have bound := single false liveFalse (by simpa using liveTrue)
        omega
    · have liveTrue : (cubeSlice vertices true).Nonempty := by
        rw [← Finset.card_pos] at liveFalse ⊢
        have positive := Finset.card_pos.mpr nonempty
        omega
      have bound := single true liveTrue (by simpa using liveFalse)
      omega

/-- Some vertex in the set has at least n minus the binary logarithm of its
size distinct one-coordinate neighbors outside the set. -/
theorem cube_exists_many_external_neighbors (n : ℕ) (vertices : Finset (Fin n → Bool))
    (nonempty : vertices.Nonempty) :
    ∃ x ∈ vertices, n - Nat.log 2 vertices.card ≤
      ((Finset.univ.filter fun i => cubeFlip x i ∉ vertices).image (cubeFlip x)).card := by
  have lowDegree : ∃ x ∈ vertices, cubeDegree vertices x ≤ Nat.log 2 vertices.card := by
    by_contra! allHigh
    have lower := cube_card_lower_of_min_degree n (Nat.log 2 vertices.card + 1)
      vertices nonempty (fun x hx => Nat.succ_le_of_lt (allHigh x hx))
    exact (not_le_of_gt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) vertices.card)) lower
  obtain ⟨x, inside, bound⟩ := lowDegree
  refine ⟨x, inside, ?_⟩
  have injective : Function.Injective (cubeFlip x) := by
    intro i j equal
    by_contra separate
    have atI := congrFun equal i
    simp only [cubeFlip, Function.update_self, Function.update_of_ne separate] at atI
    cases hi : x i <;> simp [hi] at atI
  rw [Finset.card_image_of_injective _ injective]
  have total := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun i => cubeFlip x i ∈ vertices)
  simp only [Finset.card_univ, Fintype.card_fin] at total
  unfold cubeDegree at bound
  omega

end PvsNPSimonCubeProof

theorem solution (n : ℕ) (vertices : Finset (Fin n → Bool))
    (nonempty : vertices.Nonempty) :
    ∃ x ∈ vertices, n - Nat.log 2 vertices.card ≤
      ((Finset.univ.filter fun i => ((fun i : Fin n => Function.update x i (!x i)) i) ∉ vertices).image (fun i : Fin n => Function.update x i (!x i))).card := by
  exact PvsNPSimonCubeProof.cube_exists_many_external_neighbors n vertices nonempty

