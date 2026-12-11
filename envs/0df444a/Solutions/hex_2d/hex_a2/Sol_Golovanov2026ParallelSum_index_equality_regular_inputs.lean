-- Prove2me | solution 1 for Golovanov2026ParallelSum.index_equality_regular_inputs
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T06:19:04.866722+00:00
-- url     : https://prove2.me/submissions/a83e2440-f22f-41fa-9285-1e8b83e072eb

import Mathlib
import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Theorems.hex_9e.hex_13.Thm_Golovanov2026ParallelSum_rank_kernel_image

open Matrix Golovanov2026ParallelSum Module

namespace ParallelSumRankBounds
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem add_nullity_bound (f : End F V) (n : ℕ) :
    finrank F (LinearMap.ker (f ^ (n + 1))) ≤
      finrank F (LinearMap.ker (f ^ n)) + finrank F (LinearMap.ker f) := by
  let P := LinearMap.ker (f ^ (n + 1))
  let g : P →ₗ[F] LinearMap.ker f :=
    LinearMap.codRestrict (LinearMap.ker f) ((f ^ n).comp P.subtype) (by
      intro x
      have hx := x.property
      change (↑x : V) ∈ LinearMap.ker (f ^ (n + 1)) at hx
      change f ((f ^ n) x) = 0
      simpa only [pow_succ', End.mul_apply, LinearMap.mem_ker] using hx)
  let h : LinearMap.ker g →ₗ[F] LinearMap.ker (f ^ n) :=
    LinearMap.codRestrict _ (P.subtype.comp (LinearMap.ker g).subtype) (by
      intro x
      have hx := congrArg Subtype.val (LinearMap.mem_ker.mp x.property)
      exact hx)
  have h_inj : Function.Injective h := by
    intro x y hxy
    have hv : (h x : V) = (h y : V) := congrArg (fun w : LinearMap.ker (f ^ n) => (w : V)) hxy
    exact Subtype.ext (Subtype.ext hv)
  have lower := LinearMap.finrank_le_finrank_of_injective h_inj
  have upper := Submodule.finrank_le (LinearMap.range g)
  have eq := g.finrank_range_add_finrank_ker
  change finrank F P ≤ _
  omega

theorem nullity_pow_bound (f : End F V) (n : ℕ) :
    finrank F (LinearMap.ker (f ^ n)) ≤ n * finrank F (LinearMap.ker f) := by
  induction n with
  | zero => simp [End.one_eq_id]
  | succ n ih =>
    rw [Nat.succ_mul]
    exact (add_nullity_bound f n).trans (Nat.add_le_add_right ih _)

theorem min_index_bound (f : End F V) (k : ℕ) (hk : f ^ k = 0)
    (hmin : ∀ i < k, f ^ i ≠ 0) :
    k ≤ finrank F (LinearMap.range f) + 1 := by
  have strict (i : ℕ) (hi : i < k) :
      LinearMap.ker (f ^ i) < LinearMap.ker (f ^ (i + 1)) := by
    refine lt_of_le_of_ne ?_ ?_
    · exact pow_succ' f i ▸ LinearMap.ker_le_ker_comp (f ^ i) f
    · intro eq
      have he := End.ker_pow_constant eq (k - i)
      rw [Nat.add_sub_of_le hi.le, hk, LinearMap.ker_zero] at he
      exact hmin i hi (LinearMap.ker_eq_top.mp he)
  have grow (n : ℕ) (hn : n + 1 ≤ k) :
      finrank F (LinearMap.ker f) + n ≤ finrank F (LinearMap.ker (f ^ (n + 1))) := by
    induction n with
    | zero =>
      change finrank F (LinearMap.ker f) ≤ finrank F (LinearMap.ker (f ^ 1))
      rw [pow_one]
    | succ n ih =>
      have h := Submodule.finrank_lt_finrank_of_lt (strict (n + 1) (by omega))
      have hi := ih (by omega)
      omega
  cases k with
  | zero => omega
  | succ n =>
    have h := grow n le_rfl
    change f ^ (n + 1) = 0 at hk
    rw [hk, LinearMap.ker_zero, finrank_top] at h
    have hd := f.finrank_range_add_finrank_ker
    omega

theorem matrix_min {m : ℕ} (A : Matrix (Fin m) (Fin m) F) (hA : IsNilpotent A) :
    ∃ k : ℕ, A ^ k = 0 ∧ (∀ i < k, A ^ i ≠ 0) ∧
      k ≤ A.rank + 1 ∧ m ≤ k * (m - A.rank) := by
  classical
  let f : End F (Fin m → F) := Matrix.toLinAlgEquiv' A
  have h : IsNilpotent f := hA.map Matrix.toLinAlgEquiv'
  let k := Nat.find h
  have hk : f ^ k = 0 := Nat.find_spec h
  have hmin : ∀ i < k, f ^ i ≠ 0 := fun i hi => Nat.find_min h hi
  have pows (i : ℕ) : f ^ i = 0 ↔ A ^ i = 0 := by
    rw [← map_pow Matrix.toLinAlgEquiv' A i, ← map_zero Matrix.toLinAlgEquiv']
    exact Matrix.toLinAlgEquiv'.injective.eq_iff
  have lower := nullity_pow_bound f k
  rw [hk, LinearMap.ker_zero, finrank_top, Module.finrank_fin_fun] at lower
  have hd := f.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at hd
  have rank_eq : finrank F (LinearMap.range f) = A.rank := rfl
  rw [rank_eq] at hd
  have upper := min_index_bound f k hk hmin
  rw [rank_eq] at upper
  refine ⟨k, (pows k).mp hk, fun i hi hz => hmin i hi ((pows i).mpr hz), upper, ?_⟩
  have ker_eq : finrank F (LinearMap.ker f) = m - A.rank := by omega
  simpa only [ker_eq] using lower

theorem matrix_rank_lt {m : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin m) F)
    (hA : IsNilpotent A) : A.rank < m := by
  obtain ⟨k, _, _, _, hl⟩ := matrix_min A hA
  by_contra! h
  have hz : m - A.rank = 0 := Nat.sub_eq_zero_of_le h
  rw [hz, mul_zero] at hl
  omega

theorem regular_iff_rank {m : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin m) F)
    (hA : IsNilpotent A) : IsRegularNilpotent A ↔ A.rank = m - 1 := by
  obtain ⟨k, hk, hmin, hu, hl⟩ := matrix_min A hA
  have hlt := matrix_rank_lt hm A hA
  constructor
  · rintro ⟨_, hneq⟩
    have kb : m - 1 < k := by
      by_contra! hb
      rw [← Nat.add_sub_of_le hb, pow_add, hk, zero_mul] at hneq
      exact hneq rfl
    omega
  · intro hr
    have he : m - A.rank = 1 := by omega
    rw [he, mul_one] at hl
    have ke : k = m := by omega
    subst k
    exact ⟨hk, hmin _ (by omega)⟩

end ParallelSumRankBounds

open ParallelSumRankBounds

theorem solution (m : ℕ) (hm : 2 ≤ m) (N C : Matrix (Fin m) (Fin m) ℂ) (hN : IsNilpotent N)
    (hC : IsNilpotent C) (hS : IsUnit (N + C)) (hν : IsNilpotent (parallelSum N C))
    (hind : parallelSum N C ^ (m - 2) ≠ 0) : IsRegularNilpotent N ∧ IsRegularNilpotent C := by
  have hm' : 0 < m := by omega
  obtain ⟨k, hk, _, hu, _⟩ := matrix_min (parallelSum N C) hν
  have hl : m - 2 < k := by
    by_contra! hh
    rw [← Nat.add_sub_of_le hh, pow_add, hk, zero_mul] at hind
    exact hind rfl
  have hr := (rank_kernel_image N C hS).2.2.2.1
  have nlt := matrix_rank_lt hm' N hN
  have clt := matrix_rank_lt hm' C hC
  exact ⟨(regular_iff_rank hm' N hN).2 (by omega),
         (regular_iff_rank hm' C hC).2 (by omega)⟩
