-- Prove2me | solution 1 for StrategyproofMinimax.Tree.sum_dist_level_one_ge
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:29:23.817526+00:00
-- url     : https://prove2.me/submissions/d0d8d39d-44f0-4946-ac73-b85248af416c

import Mathlib
import Definitions.hex_a3.hex_00.Def_StrategyproofMinimax_Tree_HardTree

open StrategyproofMinimax.Tree

namespace LevelOneBound

/-- In `ℓ¹`, the norm of `f` is the sum of the series `∑ᵢ |f i|`. -/
private theorem hasSum_abs {ι : Type*} (f : lp (fun _ : ι => ℝ) 1) :
    HasSum (fun i => |f i|) ‖f‖ := by
  have h := lp.hasSum_norm (p := 1) (by norm_num) f
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] at h
  exact h

/-- Subtracting the unit coordinate vector `e_a` from a point `f` of `ℓ¹` changes only the
coordinate `a`, and there the reverse triangle inequality gives
`‖f - e_a‖ ≥ ‖f‖ + 1 - 2 |f a|`. -/
private theorem norm_sub_single_ge {ι : Type*} [DecidableEq ι] (f : lp (fun _ : ι => ℝ) 1)
    (a : ι) : ‖f‖ + 1 - 2 * |f a| ≤ ‖f - lp.single 1 a (1 : ℝ)‖ := by
  have h1 : HasSum (fun i => |f i|) ‖f‖ := hasSum_abs f
  have h2 : HasSum (fun i => |(f - lp.single 1 a (1 : ℝ) : lp (fun _ : ι => ℝ) 1) i|)
      ‖f - lp.single 1 a (1 : ℝ)‖ := hasSum_abs _
  have h3 : HasSum (fun i => if i = a then 1 - 2 * |f a| else 0) (1 - 2 * |f a|) :=
    hasSum_ite_eq a _
  have h4 : HasSum (fun i => |f i| + if i = a then 1 - 2 * |f a| else 0)
      (‖f‖ + (1 - 2 * |f a|)) := h1.add h3
  have h5 : ‖f‖ + 1 - 2 * |f a| = ‖f‖ + (1 - 2 * |f a|) := by ring
  rw [h5]
  -- compare the two series term by term
  refine hasSum_le (fun i => ?_) h4 h2
  by_cases hi : i = a
  · subst hi
    have h6 : (f - lp.single 1 i (1 : ℝ) : lp (fun _ : ι => ℝ) 1) i = f i - 1 := by
      rw [lp.coeFn_sub, Pi.sub_apply, lp.single_apply_self]
    rw [h6, if_pos rfl]
    have h7 : |(1 : ℝ)| - |f i| ≤ |1 - f i| := abs_sub_abs_le_abs_sub 1 (f i)
    rw [abs_one, abs_sub_comm] at h7
    linarith
  · have h6 : (f - lp.single 1 a (1 : ℝ) : lp (fun _ : ι => ℝ) 1) i = f i := by
      rw [lp.coeFn_sub, Pi.sub_apply, lp.single_apply_ne 1 a 1 hi, sub_zero]
    rw [h6, if_neg hi, add_zero]

/-- Finitely many distinct coordinates of a point of `ℓ¹` have absolute values summing to at
most the norm. -/
private theorem sum_abs_le_norm {ι κ : Type*} [Fintype κ] (f : lp (fun _ : ι => ℝ) 1)
    (a : κ → ι) (ha : Function.Injective a) : ∑ j : κ, |f (a j)| ≤ ‖f‖ := by
  have h1 : HasSum (fun i => |f i|) ‖f‖ := hasSum_abs f
  have h2 : ∑ j : κ, |f (a j)| = ∑ i ∈ Finset.univ.map ⟨a, ha⟩, |f i| := by
    rw [Finset.sum_map]
    rfl
  rw [h2]
  exact sum_le_hasSum _ (fun i _ => abs_nonneg _) h1

end LevelOneBound

theorem solution {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) (y : HardTree m k)
    (hy : (1 : ℝ) / 2 ≤ dist y (vertex .left [])) :
    (3 * (m : ℝ) - 2) / 2 ≤ ∑ j : Fin m, dist y (vertex .left [j]) := by
  -- the metric of the tree is the `ℓ¹` distance of the ambient space
  have hd : ∀ z : HardTree m k, dist y z = ‖(y.1 : Ambient m) - z.1‖ := fun z => by
    rw [← dist_eq_norm]
    rfl
  -- the root `l⁰` sits at the origin
  have h0 : (vertex Side.left [] : HardTree m k).1 = 0 := by
    simp [vertex, vpos]
  -- since `k ≥ 1`, the level-one vertex `l¹ⱼ` sits at the unit vector of the edge `l⁰ – l¹ⱼ`
  have h1 : ∀ j : Fin m, (vertex Side.left [j] : HardTree m k).1 =
      lp.single 1 (some (Side.left, [j])) (1 : ℝ) := by
    intro j
    have hk' : List.take k [j] = [j] := List.take_of_length_le (by simpa using hk)
    simp [vertex, vpos, hk']
  -- the hypothesis says that the `ℓ¹` norm of `y` is at least `1/2`
  have hN : (1 : ℝ) / 2 ≤ ‖(y.1 : Ambient m)‖ := by
    rw [hd, h0, sub_zero] at hy
    exact hy
  -- the coordinates of `y` on the `m` level-one edges contribute at most the norm
  have hinj : Function.Injective (fun j : Fin m => (some (Side.left, [j]) : Edge m)) := by
    intro i j hij
    simpa using hij
  have hS : ∑ j : Fin m, |(y.1 : Ambient m) (some (Side.left, [j]))| ≤ ‖(y.1 : Ambient m)‖ :=
    LevelOneBound.sum_abs_le_norm y.1 _ hinj
  -- lower bound for each distance
  have hj : ∀ j : Fin m,
      ‖(y.1 : Ambient m)‖ + 1 - 2 * |(y.1 : Ambient m) (some (Side.left, [j]))| ≤
        dist y (vertex Side.left [j]) := by
    intro j
    rw [hd, h1]
    exact LevelOneBound.norm_sub_single_ge y.1 _
  -- sum the lower bounds over `j`
  have hsum : ∑ j : Fin m, (‖(y.1 : Ambient m)‖ + 1 -
      2 * |(y.1 : Ambient m) (some (Side.left, [j]))|) ≤
      ∑ j : Fin m, dist y (vertex Side.left [j]) :=
    Finset.sum_le_sum fun j _ => hj j
  have hexp : ∑ j : Fin m, (‖(y.1 : Ambient m)‖ + 1 -
      2 * |(y.1 : Ambient m) (some (Side.left, [j]))|) =
      (m : ℝ) * ‖(y.1 : Ambient m)‖ + m -
        2 * ∑ j : Fin m, |(y.1 : Ambient m) (some (Side.left, [j]))| := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
    simp only [nsmul_eq_mul, mul_one]
  rw [hexp] at hsum
  -- `m + (m - 2) ‖y‖ ≥ m + (m - 2) / 2` because `m ≥ 2` and `‖y‖ ≥ 1/2`
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hprod : 0 ≤ ((m : ℝ) - 2) * (‖(y.1 : Ambient m)‖ - 1 / 2) :=
    mul_nonneg (by linarith) (by linarith)
  linarith [hsum, hS, hprod]
