-- Prove2me | solution 1 for LenstraIP.Hyperplanes.hitIndices_card_le
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:25:19.123231+00:00
-- url     : https://prove2.me/submissions/1961d007-609b-48cb-8c12-8b820395ce09

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Definitions.hex_49.hex_e5.Def_KannanLattice_Core_Lattice
import Definitions.hex_ba.hex_d4.Def_LenstraIP_Hyperplanes_LatticeData

/-!
A direct proof of LenstraIP.Hyperplanes.hitIndices_card_le.

The integer interval count is adapted from the accepted Prove2Me submission
https://prove2.me/api/v1/submissions/c0ee4b35-8fa8-440c-b0e4-32efebcfe627/solution .
The Gram-Schmidt height calculation is adapted from
https://prove2.me/api/v1/submissions/9b5214ee-f33b-49da-b537-eadfb7531ca4/solution .
Both public contributions are distributed under Prove2Me's Apache-2.0 terms.
The normalization, orthogonal coordinate estimate, and assembly below establish
this target directly, without importing any of the three target theorems.
-/

set_option maxHeartbeats 1000000

open InnerProductSpace KannanLattice.Core LenstraIP.Hyperplanes

namespace F9HyperplaneCount

private theorem count (s a R : ℝ) (hs : 0 < |s|) (hR : 0 ≤ R) (S : Set ℤ)
    (hS : ∀ j ∈ S, |(j : ℝ) * s - a| ≤ R) :
    S.Finite ∧ (S.ncard : ℝ) - 1 ≤ 2 * R / |s| := by
  have hs0 : s ≠ 0 := abs_pos.1 hs
  have key : ∀ j ∈ S, |(j : ℝ) - a / s| ≤ R / |s| := by
    intro j hj
    rw [le_div_iff₀ hs, ← abs_mul, sub_mul, div_mul_cancel₀ _ hs0]
    exact hS j hj
  have hsub : S ⊆ ↑(Finset.Icc ⌈a / s - R / |s|⌉ ⌊a / s + R / |s|⌋) := by
    intro j hj
    have := abs_le.1 (key j hj)
    simp only [Finset.coe_Icc, Set.mem_Icc]
    exact ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  rcases S.eq_empty_or_nonempty with h | ⟨j, hj⟩
  · subst h
    simp only [Set.ncard_empty, Nat.cast_zero, zero_sub]
    have : 0 ≤ 2 * R / |s| := by positivity
    linarith
  · have hc := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset, Int.card_Icc] at hc
    have hj' := hsub hj
    simp only [Finset.coe_Icc, Set.mem_Icc] at hj'
    have hc' : (S.ncard : ℤ) ≤ ⌊a / s + R / |s|⌋ + 1 - ⌈a / s - R / |s|⌉ := by omega
    have hcR : (S.ncard : ℝ) ≤ (⌊a / s + R / |s|⌋ : ℝ) + 1 - (⌈a / s - R / |s|⌉ : ℝ) := by
      exact_mod_cast hc'
    have h1 : ((⌊a / s + R / |s|⌋ : ℤ) : ℝ) ≤ a / s + R / |s| := Int.floor_le _
    have h2 : a / s - R / |s| ≤ ((⌈a / s - R / |s|⌉ : ℤ) : ℝ) := Int.le_ceil _
    have : 2 * R / |s| = R / |s| + R / |s| := by ring
    linarith

/-- The final Gram-Schmidt vector is a normal to the preceding hyperplane,
and its norm equals the distance used in the definition of hgt. -/
private theorem normal_data (k : ℕ)
    (b : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) :
    let g := gramSchmidt ℝ b (Fin.last k)
    b (Fin.last k) - g ∈ hyperplane b ∧
      (∀ w ∈ hyperplane b, inner ℝ g w = 0) ∧ hgt b = ‖g‖ := by
  dsimp only
  set W := Submodule.span ℝ (Set.range (b ∘ Fin.castSucc)) with hW
  set g := gramSchmidt ℝ b (Fin.last k) with hg
  have set1 : Set.range (b ∘ Fin.castSucc) = b '' Set.Iio (Fin.last k) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i.castSucc, Fin.castSucc_lt_last i, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨i.castPred (ne_of_lt hi), ?_⟩
      simp
  have diff : b (Fin.last k) - g ∈ W := by
    have h := gramSchmidt_def'' ℝ b (Fin.last k)
    rw [← hg] at h
    have : b (Fin.last k) - g = ∑ i ∈ Finset.Iio (Fin.last k),
        (inner ℝ (gramSchmidt ℝ b i) (b (Fin.last k)) / (‖gramSchmidt ℝ b i‖ : ℝ) ^ 2)
          • gramSchmidt ℝ b i := by
      conv_lhs => arg 1; rw [h]
      exact add_sub_cancel_left _ _
    rw [this]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
    have h1 : gramSchmidt ℝ b i ∈ Submodule.span ℝ (b '' Set.Iio (Fin.last k)) :=
      gramSchmidt_mem_span ℝ b (le_refl i) |> fun h => by
        refine Submodule.span_mono (Set.image_mono fun x hx => ?_) h
        exact lt_of_le_of_lt hx (Finset.mem_Iio.mp hi)
    rwa [← set1] at h1
  have orth : ∀ w ∈ W, inner ℝ g w = 0 := by
    intro w hw
    rw [hW, set1, ← span_gramSchmidt_Iio ℝ b] at hw
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      exact gramSchmidt_orthogonal ℝ b (ne_of_gt hi)
    | zero => exact inner_zero_right _
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]
  refine ⟨diff, orth, ?_⟩
  change Metric.infDist (b (Fin.last k)) (W : Set _) = ‖g‖
  refine le_antisymm ?_ ?_
  · have := Metric.infDist_le_dist_of_mem
      (x := b (Fin.last k)) (s := (W : Set (EuclideanSpace ℝ (Fin (k + 1))))) diff
    rwa [dist_eq_norm, sub_sub_cancel] at this
  · refine (Metric.le_infDist ⟨0, W.zero_mem⟩).mpr fun w hw => ?_
    rw [dist_eq_norm]
    have e1 : b (Fin.last k) - w = g + (b (Fin.last k) - g - w) := by abel
    have o : inner ℝ g (b (Fin.last k) - g - w) = 0 := orth _ (W.sub_mem diff hw)
    have pyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) _ _ o
    rw [← e1] at pyth
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    nlinarith [norm_nonneg (b (Fin.last k) - g - w), pyth]

end F9HyperplaneCount

theorem solution (k : ℕ)
    (b : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 1)))
    (hb : LinearIndependent ℝ b)
    (p : EuclideanSpace ℝ (Fin (k + 1))) (R : ℝ) (hR : 0 < R) :
    (hitIndices b p R).Finite ∧
      ((hitIndices b p R).ncard : ℝ) - 1 ≤ 2 * R / hgt b := by
  classical
  let g := gramSchmidt ℝ b (Fin.last k)
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr (gramSchmidt_ne_zero _ hb)
  obtain ⟨hdiff, horth, hheight⟩ := F9HyperplaneCount.normal_data k b
  change b (Fin.last k) - g ∈ hyperplane b at hdiff
  change ∀ w ∈ hyperplane b, inner ℝ g w = 0 at horth
  change hgt b = ‖g‖ at hheight
  let u := (‖g‖⁻¹ : ℝ) • g
  have hunorm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hgn),
      inv_mul_cancel₀ hgn.ne']
  have huorth : ∀ w ∈ hyperplane b, inner ℝ u w = 0 := by
    intro w hw
    dsimp only [u]
    rw [real_inner_smul_left, horth w hw, mul_zero]
  have hinner : inner ℝ g (b (Fin.last k)) = ‖g‖ ^ 2 := by
    have hz := horth _ hdiff
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at hz
    linarith
  have hus : inner ℝ u (b (Fin.last k)) = ‖g‖ := by
    dsimp only [u]
    rw [real_inner_smul_left, hinner, sq, inv_mul_cancel_left₀ hgn.ne']
  have hmem : ∀ j ∈ hitIndices b p R, |(j : ℝ) * ‖g‖ - inner ℝ u p| ≤ R := by
    intro j hj
    obtain ⟨x, hx, hxH⟩ := hj
    have hzero := huorth _ hxH
    rw [inner_sub_right, inner_smul_right, hus] at hzero
    have heq : (j : ℝ) * ‖g‖ - inner ℝ u p = inner ℝ u (x - p) := by
      rw [inner_sub_right]
      linarith
    rw [heq]
    calc |inner ℝ u (x - p)| ≤ ‖u‖ * ‖x - p‖ := abs_real_inner_le_norm _ _
      _ ≤ R := by
        rw [hunorm, one_mul, ← dist_eq_norm]
        exact hx
  have hcount := F9HyperplaneCount.count ‖g‖ (inner ℝ u p) R
    (by simpa only [abs_of_pos hgn] using hgn) hR.le (hitIndices b p R) hmem
  simpa only [abs_of_pos hgn, hheight] using hcount

#print axioms solution
