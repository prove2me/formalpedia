-- Prove2me | solution 1 for DirectedOpinion.NoMemory.delta_pow_expansion
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:32:13.286407+00:00
-- url     : https://prove2.me/submissions/1c0bdd29-f58e-45ba-9db4-236e0f83fb73

import Mathlib
import Definitions.hex_e8.hex_48.Def_DirectedOpinion_NoMemory_Setting
open MeasureTheory ProbabilityTheory

open DirectedOpinion.NoMemory

/-- Appending one step at the bottom of a path multiplies the relative path weight by the weight
of the new edge (or by `0` if the step does not lead to a child). -/
private theorem dpe_pathW_append_singleton (n : Label → ℕ) (w : Label → ℕ → ℝ) (i t : Label)
    (j : ℕ) :
    pathW n w i (t ++ [j]) =
      pathW n w i t * (if j < n (i ++ t) then w (i ++ t) j else 0) := by
  induction t generalizing i with
  | nil => simp [pathW]
  | cons k t ih =>
    have h1 : i ++ k :: t = i ++ [k] ++ t := by
      rw [List.append_assoc, List.singleton_append]
    rw [List.cons_append, pathW, pathW, ih (i ++ [k]), h1, mul_assoc]

/-- The weighted sum over generation `l + 1` below `i` is the weighted sum over generation `l`
of the one-step sums over the children. -/
private theorem dpe_level_succ_sum (n : Label → ℕ) (w : Label → ℕ → ℝ) (g : Label → ℝ)
    (i : Label) (l : ℕ) :
    ∑ t ∈ level n i (l + 1), pathW n w i t * g (i ++ t) =
      ∑ t ∈ level n i l,
        pathW n w i t * ∑ j ∈ Finset.range (n (i ++ t)), w (i ++ t) j * g (i ++ t ++ [j]) := by
  -- the families of children of two different nodes of generation `l` are disjoint
  have hdisj : ((level n i l : Finset Label) : Set Label).PairwiseDisjoint
      (fun t => (Finset.range (n (i ++ t))).image (fun j => t ++ [j])) := by
    intro t1 _ t2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨j2, _, h⟩ := Finset.mem_image.mp hx2
    exact hne (List.append_inj' h rfl).1.symm
  rw [level, Finset.sum_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro t _
  -- the children of one node are listed without repetition
  have hinj : Set.InjOn (fun j => t ++ [j])
      ((Finset.range (n (i ++ t)) : Finset ℕ) : Set ℕ) := by
    intro j1 _ j2 _ h
    exact List.singleton_injective (List.append_cancel_left h)
  rw [Finset.sum_image hinj, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [dpe_pathW_append_singleton, if_pos (Finset.mem_range.mp hj), List.append_assoc, mul_assoc]

/-- Pascal's rule in the form used in the induction step: for every real sequence `a`,
`∑_{l ≤ s} C(s,l) lam^(s-l) (a (l+1) + lam * a l) = ∑_{l ≤ s+1} C(s+1,l) lam^(s+1-l) a l`. -/
private theorem dpe_binom_step (lam : ℝ) (a : ℕ → ℝ) (s : ℕ) :
    ∑ l ∈ Finset.range (s + 1),
        ((s.choose l : ℝ) * lam ^ (s - l)) * (a (l + 1) + lam * a l) =
      ∑ l ∈ Finset.range (s + 1 + 1), (((s + 1).choose l : ℝ) * lam ^ (s + 1 - l)) * a l := by
  -- the terms carrying `lam * a l`, reindexed by `l ↦ l + 1`
  have hB : ∑ l ∈ Finset.range (s + 1), ((s.choose l : ℝ) * lam ^ (s - l)) * (lam * a l) =
      ∑ l ∈ Finset.range (s + 1), ((s.choose (l + 1) : ℝ) * lam ^ (s - l)) * a (l + 1)
        + lam ^ (s + 1) * a 0 := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ _ s, Nat.choose_succ_self,
      Nat.choose_zero_right, Nat.cast_zero, Nat.cast_one, zero_mul, zero_mul, add_zero, one_mul,
      Nat.sub_zero, pow_succ, mul_assoc]
    congr 1
    apply Finset.sum_congr rfl
    intro l hl
    have hl' : s - l = (s - (l + 1)) + 1 := by
      have := Finset.mem_range.mp hl
      omega
    rw [hl', pow_succ]
    ring
  -- Pascal's rule for the terms of the right-hand side with index `l + 1`
  have hR : ∀ l ∈ Finset.range (s + 1),
      (((s + 1).choose (l + 1) : ℝ) * lam ^ (s + 1 - (l + 1))) * a (l + 1) =
        ((s.choose l : ℝ) * lam ^ (s - l)) * a (l + 1) +
          ((s.choose (l + 1) : ℝ) * lam ^ (s - l)) * a (l + 1) := by
    intro l _
    rw [Nat.choose_succ_succ', Nat.cast_add, Nat.add_sub_add_right]
    ring
  have hL : ∀ l ∈ Finset.range (s + 1),
      ((s.choose l : ℝ) * lam ^ (s - l)) * (a (l + 1) + lam * a l) =
        ((s.choose l : ℝ) * lam ^ (s - l)) * a (l + 1) +
          ((s.choose l : ℝ) * lam ^ (s - l)) * (lam * a l) := by
    intro l _
    rw [mul_add]
  rw [Finset.sum_range_succ' _ (s + 1), Finset.sum_congr rfl hR, Finset.sum_congr rfl hL,
    Finset.sum_add_distrib, Finset.sum_add_distrib, hB, Nat.choose_zero_right, Nat.cast_one,
    one_mul, Nat.sub_zero, add_assoc]

theorem solution (n : Label → ℕ) (w : Label → ℕ → ℝ) (lam : ℝ) (f : Label → ℝ)
    (i : Label) (s : ℕ) :
    (treeOp n w lam)^[s] f i =
      ∑ l ∈ Finset.range (s + 1), ∑ t ∈ level n i l,
        pathW n w i t * ((s.choose l : ℝ) * lam ^ (s - l)) * f (i ++ t) := by
  induction s generalizing f with
  | zero => simp [level, pathW]
  | succ s ih =>
    -- `Δ^(s+1) f = Δ^s (Δ f)`, and the induction hypothesis is applied to `Δ f`
    rw [Function.iterate_succ_apply, ih (treeOp n w lam f)]
    -- one application of `Δ` moves the generation sum one level down
    have hL : ∀ l ∈ Finset.range (s + 1),
        ∑ t ∈ level n i l,
            pathW n w i t * ((s.choose l : ℝ) * lam ^ (s - l)) * treeOp n w lam f (i ++ t) =
          ((s.choose l : ℝ) * lam ^ (s - l)) *
            ((∑ t ∈ level n i (l + 1), pathW n w i t * f (i ++ t)) +
              lam * ∑ t ∈ level n i l, pathW n w i t * f (i ++ t)) := by
      intro l _
      rw [dpe_level_succ_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [treeOp]
      ring
    have hR : ∀ l ∈ Finset.range (s + 1 + 1),
        ∑ t ∈ level n i l,
            pathW n w i t * (((s + 1).choose l : ℝ) * lam ^ (s + 1 - l)) * f (i ++ t) =
          (((s + 1).choose l : ℝ) * lam ^ (s + 1 - l)) *
            ∑ t ∈ level n i l, pathW n w i t * f (i ++ t) := by
      intro l _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR]
    exact dpe_binom_step lam (fun l => ∑ t ∈ level n i l, pathW n w i t * f (i ++ t)) s
