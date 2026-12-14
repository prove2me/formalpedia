-- Prove2me | solution 1 for Kakeya.volume_biUnion_closedBall_image_le
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:57:13.702898+00:00
-- url     : https://prove2.me/submissions/065650d9-fc6b-43d0-b9ec-ab09d0560675

/-
Kakeya/Tube.lean

Thin tubes in `ℝ² = Fin 2 → ℝ`: the rotation, the standard rectangle, the tube, its measure,
its containment in a strip, and (below) the two-tube intersection bound.
-/
import Mathlib
import Definitions.hex_d1.hex_e5.Def_Kakeya_Hausdorff_Defs
import Definitions.hex_15.hex_8b.Def_Kakeya_Tube_Defs

open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

namespace Kakeya



lemma rotLin_apply (θ : ℝ) (x : Fin 2 → ℝ) :
    rotLin θ x = ![Real.cos θ * x 0 + Real.sin θ * x 1,
                   -Real.sin θ * x 0 + Real.cos θ * x 1] := by
  rw [rotLin, Matrix.toLin'_apply]
  ext i; fin_cases i <;>
    simp [rotM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma det_rotLin (θ : ℝ) : LinearMap.det (rotLin θ) = 1 := by
  rw [rotLin, LinearMap.det_toLin', Matrix.det_fin_two]
  simp only [rotM, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf
  rw [Real.cos_sq_add_sin_sq]

lemma volume_rotLin (θ : ℝ) (A : Set (Fin 2 → ℝ)) : volume (rotLin θ '' A) = volume A := by
  rw [Measure.addHaar_image_linearMap (μ := volume) (f := rotLin θ) A, det_rotLin]
  simp

lemma volume_image_add (c : Fin 2 → ℝ) (A : Set (Fin 2 → ℝ)) :
    volume ((fun x => x + c) '' A) = volume A := by
  have key : (fun x : Fin 2 → ℝ => x + c) '' A = (fun x : Fin 2 → ℝ => -c + x) ⁻¹' A := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy
      exact ⟨-c + y, hy, by abel⟩
  rw [key]
  exact measure_preimage_add volume (-c) A

end Kakeya
/-
Kakeya/Cover.lean

The multi-scale covering argument (the Córdoba route to the planar Kakeya theorem).

The main results of this file are

* `volume_biUnion_closedBall_image_le` and `volume_cthickening_image_le` — a subset of a segment of
  `1`-dimensional length `λ` has an `r`-neighbourhood of area at least `2 r λ`; this converts the
  one-dimensional covering of a Kakeya segment into a lower bound for the area of its intersection
  with a tube;
* `cover_setup` — the scale decomposition of an arbitrary small-diameter countable cover, the
  disjoint refinement into threshold layers `Hs k`, and the one-dimensional coverage inequality
  `3/4 ≤ ∑ k, lam k θ`;
* `cover_sum_bound_core` — the multi-scale counting bound, assembling the discrete operator bound
  of `Kakeya.Operator` with the direction-circle pigeonhole;
* `cover_sum_bound` — the resulting statement consumed by `Kakeya.Hausdorff`: for every `d < 2`
  there is `c ≠ 0` with `∑ₙ (ediam (t n)) ^ d ≥ c` for *every* countable cover `t` of a Kakeya set
  by sets of diameter at most `1/16`.

The final assembly into `dimH E = 2` is in `Kakeya.Main`.
-/


open scoped MeasureTheory ENNReal NNReal Topology BigOperators
open MeasureTheory Set Topology Metric Finset

namespace Kakeya

/-! ### Elementary sup-norm computations in `Fin 2 → ℝ` -/



lemma norm_perp_le (θ : ℝ) : ‖(![-Real.sin θ, Real.cos θ] : Fin 2 → ℝ)‖ ≤ 1 := by
  rw [Pi.norm_def, show (1 : ℝ) = ((1 : NNReal) : ℝ) by simp, NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ => ?_
  fin_cases i
  · rw [← NNReal.coe_le_coe]; simpa using Real.abs_sin_le_one θ
  · rw [← NNReal.coe_le_coe]; simpa using Real.abs_cos_le_one θ

/-- Decomposition of a vector in the frame of `dirFi2 θ`. -/
lemma rotLin_neg_pair (θ : ℝ) (p : Fin 2 → ℝ) :
    rotLin (-θ) p = p 0 • dirFi2 θ + p 1 • ![-Real.sin θ, Real.cos θ] := by
  ext i; fin_cases i <;>
    simp [rotLin_apply, dirFi2, smul_eq_mul, Real.cos_neg, Real.sin_neg] <;> ring

end Kakeya


open scoped MeasureTheory ENNReal NNReal Topology BigOperators
open MeasureTheory Set Topology Metric Finset

open Kakeya

/-! ### Elementary sup-norm computations in `Fin 2 → ℝ` -/



theorem solution (θ : ℝ) (a : Fin 2 → ℝ) (A : Set ℝ) (r : ℝ) :
    2 * ENNReal.ofReal r * volume A
      ≤ volume (⋃ s ∈ A, Metric.closedBall (a + s • dirFi2 θ) r) := by
  set X : Set (Fin 2 → ℝ) :=
    Set.pi univ (fun i : Fin 2 => if i = 0 then A else Set.Icc (-r) r) with hX
  have hXmem : ∀ p : Fin 2 → ℝ, p ∈ X ↔ p 0 ∈ A ∧ |p 1| ≤ r := by
    intro p
    rw [hX, Set.mem_pi]
    constructor
    · intro h
      refine ⟨by simpa using h 0 (mem_univ 0), ?_⟩
      have h1 : p 1 ∈ Set.Icc (-r) r := by simpa using h 1 (mem_univ 1)
      rw [Set.mem_Icc] at h1
      exact abs_le.mpr h1
    · rintro ⟨h0, h1⟩ i hi
      fin_cases i
      · exact h0
      · simpa using (abs_le.mp h1 : p 1 ∈ Set.Icc (-r) r)
  have hXvol : volume X = volume A * ENNReal.ofReal (2 * r) := by
    rw [hX, volume_pi, Measure.pi_pi, Fin.prod_univ_two]
    simp only [Fin.isValue]
    rw [if_true, if_neg (by decide : ¬ ((1 : Fin 2) = 0)), Real.volume_Icc]
    congr 1
    ring
  have hvol : volume ((fun p : Fin 2 → ℝ => rotLin (-θ) p + a) '' X) = volume X := by
    have h1 : (fun p : Fin 2 → ℝ => rotLin (-θ) p + a) '' X
        = (fun x : Fin 2 → ℝ => x + a) '' (rotLin (-θ) '' X) := by
      rw [Set.image_image]
    rw [h1, volume_image_add, volume_rotLin]
  have hsub : (fun p : Fin 2 → ℝ => rotLin (-θ) p + a) '' X
      ⊆ ⋃ s ∈ A, Metric.closedBall (a + s • dirFi2 θ) r := by
    rintro z ⟨p, hp, rfl⟩
    obtain ⟨hp0, hp1⟩ := (hXmem p).mp hp
    have hdec : rotLin (-θ) p = p 0 • dirFi2 θ + p 1 • ![-Real.sin θ, Real.cos θ] :=
      rotLin_neg_pair θ p
    refine Set.mem_iUnion.mpr ⟨p 0, Set.mem_iUnion.mpr ⟨hp0, ?_⟩⟩
    rw [Metric.mem_closedBall]
    have hsub2 : rotLin (-θ) p + a - (a + p 0 • dirFi2 θ)
        = p 1 • ![-Real.sin θ, Real.cos θ] := by rw [hdec]; abel
    rw [dist_eq_norm, hsub2, norm_smul, Real.norm_eq_abs]
    calc |p 1| * ‖(![-Real.sin θ, Real.cos θ] : Fin 2 → ℝ)‖
        ≤ |p 1| * 1 := mul_le_mul_of_nonneg_left (norm_perp_le θ) (abs_nonneg _)
      _ = |p 1| := by ring
      _ ≤ r := hp1
  calc 2 * ENNReal.ofReal r * volume A
      = volume A * ENNReal.ofReal (2 * r) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        ring
    _ = volume X := hXvol.symm
    _ = volume ((fun p : Fin 2 → ℝ => rotLin (-θ) p + a) '' X) := hvol.symm
    _ ≤ volume (⋃ s ∈ A, Metric.closedBall (a + s • dirFi2 θ) r) := measure_mono hsub
