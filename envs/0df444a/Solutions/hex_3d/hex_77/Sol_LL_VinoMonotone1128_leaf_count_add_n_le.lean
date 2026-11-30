-- Prove2me | solution 1 for LL_VinoMonotone1128.leaf_count_add_n_le
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-28T15:34:21.128057+00:00
-- url     : https://prove2.me/submissions/9af8f2d7-72db-4596-8e9b-f309e112954f

import Mathlib

namespace VinoMonoAux

/-- Number of points of `X` that `f` sends to `v`, as a real number. -/
noncomputable def cnt {X V : Type*} [Fintype X] [DecidableEq V] (f : X → V) (v : V) : ℝ :=
  ((Finset.univ.filter (fun x => f x = v)).card : ℝ)

lemma sum_ind {X V : Type*} [Fintype X] [DecidableEq V] (f : X → V) (v : V) :
    ∑ x, (if f x = v then (1 : ℝ) else 0) = cnt f v := by
  simp [cnt]

lemma cnt_nonneg {X V : Type*} [Fintype X] [DecidableEq V] (f : X → V) (v : V) : 0 ≤ cnt f v := by
  unfold cnt; positivity

lemma cnt_eq_zero {X V : Type*} [Fintype X] [DecidableEq V] (f : X → V) (v : V)
    (hv : v ∉ Finset.univ.image f) : cnt f v = 0 := by
  unfold cnt
  have : Finset.univ.filter (fun x => f x = v) = ∅ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]
    intro h; exact hv (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, h⟩)
  simp [this]

/-- Fiberwise form: summing a function of `f y` over `y`. -/
lemma sum_fiber {X V : Type*} [Fintype X] [DecidableEq V] (f : X → V) (g : V → ℝ) :
    ∑ y, g (f y) = ∑ w ∈ Finset.univ.image f, cnt f w * g w := by
  rw [Finset.sum_comp]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp [cnt, nsmul_eq_mul]

/-- Cauchy–Schwarz for representation counts: a shifted equation `f x = f y + d`
has at most as many solutions as the unshifted one. -/
lemma shifted_le {X V : Type*} [Fintype X] [DecidableEq V] [AddCommGroup V] (f : X → V) (d : V) :
    ∑ x, ∑ y, (if f x = f y + d then (1 : ℝ) else 0)
      ≤ ∑ x, ∑ y, (if f x = f y then (1 : ℝ) else 0) := by
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x y => if f x = f y then (1 : ℝ) else 0)]
  simp only [sum_ind]
  set T := Finset.univ.image f with hT
  clear_value T
  have hA : ∑ y, cnt f (f y + d) = ∑ w ∈ T, cnt f w * cnt f (w + d) := by
    rw [hT]; exact sum_fiber f (fun v => cnt f (v + d))
  have hB : ∑ y, cnt f (f y) = ∑ w ∈ T, cnt f w * cnt f w := by
    rw [hT]; exact sum_fiber f (fun v => cnt f v)
  rw [hA, hB]
  -- the shifted squares are bounded by the unshifted ones
  have hshift : ∑ w ∈ T, cnt f (w + d) ^ 2 ≤ ∑ w ∈ T, cnt f w ^ 2 := by
    have himg : ∑ w ∈ T, cnt f (w + d) ^ 2 = ∑ u ∈ T.image (· + d), cnt f u ^ 2 := by
      exact (Finset.sum_image (f := fun u => cnt f u ^ 2) (s := T) (g := fun x => x + d)
        (fun a _ b _ h => by simpa using h)).symm
    rw [himg]
    have hsub1 : T.image (· + d) ⊆ T.image (· + d) ∪ T := Finset.subset_union_left
    have hsub2 : T ⊆ T.image (· + d) ∪ T := Finset.subset_union_right
    calc ∑ u ∈ T.image (· + d), cnt f u ^ 2
        ≤ ∑ u ∈ T.image (· + d) ∪ T, cnt f u ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ => sq_nonneg _)
      _ = ∑ u ∈ T, cnt f u ^ 2 := by
          symm
          apply Finset.sum_subset hsub2
          intro u _ hu
          rw [cnt_eq_zero f u (hT ▸ hu)]; ring
  have hpt : ∀ w ∈ T, cnt f w * cnt f (w + d) ≤ (cnt f w ^ 2 + cnt f (w + d) ^ 2) / 2 := by
    intro w _
    nlinarith [sq_nonneg (cnt f w - cnt f (w + d))]
  calc ∑ w ∈ T, cnt f w * cnt f (w + d)
      ≤ ∑ w ∈ T, (cnt f w ^ 2 + cnt f (w + d) ^ 2) / 2 := Finset.sum_le_sum hpt
    _ = (∑ w ∈ T, cnt f w ^ 2 + ∑ w ∈ T, cnt f (w + d) ^ 2) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
    _ ≤ (∑ w ∈ T, cnt f w ^ 2 + ∑ w ∈ T, cnt f w ^ 2) / 2 := by linarith
    _ = ∑ w ∈ T, cnt f w * cnt f w := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun w _ => ?_
        ring

/-- The vector of power sums `(∑ᵢ (xᵢ+1)^(j+1))_{j < n}`. -/
noncomputable def S (n : ℕ) {c P : ℕ} (x : Fin c → Fin P) : Fin n → ℝ :=
  fun j => ∑ i : Fin c, (((x i).val + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1)

lemma S_append (n b m P : ℕ) (u : Fin b → Fin P) (w : Fin m → Fin P) :
    S n (Fin.append u w) = S n u + S n w := by
  funext j
  simp [S, Fin.sum_univ_add]

end VinoMonoAux

open Classical VinoMonoAux in
theorem solution :
    ∀ n b P : ℕ,
      ∑ x : Fin (b + n) → Fin P, ∑ y : Fin (b + n) → Fin P,
        (if (∀ j : Fin n,
            ∑ i : Fin (b + n), (((x i).val + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1)
              = ∑ i : Fin (b + n), (((y i).val + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1))
          then (1 : ℝ) else 0)
      ≤ (P : ℝ) ^ (2 * n) *
        ∑ x : Fin b → Fin P, ∑ y : Fin b → Fin P,
          (if (∀ j : Fin n,
              ∑ i : Fin b, (((x i).val + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1)
                = ∑ i : Fin b, (((y i).val + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1))
            then (1 : ℝ) else 0) := by
  intro n b P
  -- rewrite both indicator conditions as equalities of power-sum vectors
  have hcond : ∀ {c : ℕ} (x y : Fin c → Fin P),
      (if (∀ j : Fin n,
          ∑ i : Fin c, (((x i).val + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1)
            = ∑ i : Fin c, (((y i).val + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1)) then (1 : ℝ) else 0)
        = if S n x = S n y then (1 : ℝ) else 0 := by
    intro c x y
    by_cases h : S n x = S n y
    · rw [if_pos h, if_pos]; intro j; exact congrFun h j
    · rw [if_neg h, if_neg]; intro h'; exact h (funext h')
  simp only [hcond]
  set B := ∑ x : Fin b → Fin P, ∑ y : Fin b → Fin P, (if S n x = S n y then (1 : ℝ) else 0)
  -- split each variable vector into its first b and last n coordinates
  have hsplit : ∀ g : (Fin (b + n) → Fin P) → ℝ,
      ∑ x, g x = ∑ u : Fin b → Fin P, ∑ w : Fin n → Fin P, g (Fin.append u w) := by
    intro g
    calc ∑ x, g x
        = ∑ p : (Fin b → Fin P) × (Fin n → Fin P), g (Fin.appendEquiv b n p) :=
          (Fintype.sum_equiv (Fin.appendEquiv b n) _ _ (fun _ => rfl)).symm
      _ = ∑ u : Fin b → Fin P, ∑ w : Fin n → Fin P, g (Fin.append u w) := by
          rw [Fintype.sum_prod_type]; rfl
  rw [hsplit]
  simp only [hsplit, S_append]
  -- reorder to put the last-n coordinates outside
  have hreord :
      ∑ u : Fin b → Fin P, ∑ w : Fin n → Fin P, ∑ u' : Fin b → Fin P, ∑ w' : Fin n → Fin P,
          (if S n u + S n w = S n u' + S n w' then (1 : ℝ) else 0)
        = ∑ w : Fin n → Fin P, ∑ w' : Fin n → Fin P, ∑ u : Fin b → Fin P,
            ∑ u' : Fin b → Fin P,
              (if S n u = S n u' + (S n w' - S n w) then (1 : ℝ) else 0) := by
    have hF : ∀ (u u' : Fin b → Fin P) (w w' : Fin n → Fin P),
        (if S n u + S n w = S n u' + S n w' then (1 : ℝ) else 0)
          = if S n u = S n u' + (S n w' - S n w) then (1 : ℝ) else 0 := by
      intro u u' w w'
      congr 1
      apply propext
      constructor
      · intro h; rw [add_sub, ← h]; abel
      · intro h; rw [h]; abel
    simp only [hF]
    calc _ = ∑ w : Fin n → Fin P, ∑ u : Fin b → Fin P, ∑ u' : Fin b → Fin P,
              ∑ w' : Fin n → Fin P,
                (if S n u = S n u' + (S n w' - S n w) then (1 : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ w : Fin n → Fin P, ∑ u : Fin b → Fin P, ∑ w' : Fin n → Fin P,
              ∑ u' : Fin b → Fin P,
                (if S n u = S n u' + (S n w' - S n w) then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hreord]
  calc ∑ w : Fin n → Fin P, ∑ w' : Fin n → Fin P, ∑ u : Fin b → Fin P,
          ∑ u' : Fin b → Fin P,
            (if S n u = S n u' + (S n w' - S n w) then (1 : ℝ) else 0)
      ≤ ∑ w : Fin n → Fin P, ∑ w' : Fin n → Fin P, B :=
        Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun w' _ =>
          shifted_le (S n) (S n w' - S n w)
    _ = (P : ℝ) ^ (2 * n) * B := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring
