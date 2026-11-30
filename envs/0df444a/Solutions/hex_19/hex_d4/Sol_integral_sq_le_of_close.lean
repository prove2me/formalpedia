-- Prove2me | solution 1 for integral_sq_le_of_close
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:18:30.423821+00:00
-- url     : https://prove2.me/submissions/782ee679-671c-44f4-80f0-4fabc0ee17d9

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_a4.hex_db.Thm_DiskNice_add
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
theorem _root_.solution {q F : ℂ → ℝ} (hq : MemLp q 2 (volume.restrict (ball (0 : ℂ) 1))) (hF : MemLp F 2 (volume.restrict (ball (0 : ℂ) 1))) {A0 δ : ℝ}
    (hFb : ∫ x in ball (0 : ℂ) 1, F x ^ 2 ≤ A0 ^ 2) (hδ1 : δ ≤ 1) (hδ0 : 0 ≤ δ)
    (hd : ∫ x in ball (0 : ℂ) 1, (q x - F x) ^ 2 ≤ δ ^ 2) :
    ∫ x in ball (0 : ℂ) 1, q x ^ 2 ≤ √(2 * A0 ^ 2 + 2) ^ 2 := by
  rw [Real.sq_sqrt (by positivity)]
  have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
  have i1 := hF.integrable_sq
  have i2 := (hq.sub hF).integrable_sq
  calc ∫ x in ball (0 : ℂ) 1, q x ^ 2
      ≤ ∫ x in ball (0 : ℂ) 1, (2 * F x ^ 2 + 2 * (q x - F x) ^ 2) := by
        refine integral_mono hq.integrable_sq ((i1.const_mul 2).add (i2.const_mul 2)) fun x => ?_
        nlinarith [sq_nonneg (q x - 2 * F x)]
    _ = 2 * (∫ x in ball (0 : ℂ) 1, F x ^ 2) + 2 * ∫ x in ball (0 : ℂ) 1, (q x - F x) ^ 2 := by
        rw [integral_add (f := fun x => 2 * F x ^ 2) (g := fun x => 2 * (q x - F x) ^ 2)
          (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ 2 * A0 ^ 2 + 2 := by linarith
