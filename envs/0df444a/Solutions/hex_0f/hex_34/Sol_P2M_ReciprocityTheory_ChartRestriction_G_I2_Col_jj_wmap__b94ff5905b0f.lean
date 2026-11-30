-- Prove2me | solution 1 for P2M_ReciprocityTheory_ChartRestriction_G_I2_Col_jj_wmap__b94ff5905b0f
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:28:11.644166+00:00
-- url     : https://prove2.me/submissions/b95c78c9-55b3-4c7c-aa07-101f7964d3bd

import Definitions.hex_0b.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SecondProjectionOrthogonalComplement
import Definitions.hex_e6.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitA
import Mathlib.Tactic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {ι : Type} [Fintype ι]
variable (K : Submodule ℝ (EuclideanSpace ℂ ι))
variable {K}
variable (hK : ∀ a ∈ K, ∀ b ∈ K, (Hf a b).im = 0)
include hK
theorem _root_.solution (v : EuclideanSpace ℂ ι) : jj K (wmap K v) = p2 K v  := by
  have hHf : ∀ a b : EuclideanSpace ℂ ι, Hf a b = inner ℂ b a := by
    intro a b
    simp [Hf, PiLp.inner_apply]
  have horth : Orthonormal ℂ (e K) := by
    rw [orthonormal_iff_ite]
    intro i j
    have him : (inner ℂ (e K i) (e K j) : ℂ).im = 0 := by
      rw [← hHf]
      exact hK _ (ob K j).2 _ (ob K i).2
    have hre : (inner ℂ (e K i) (e K j) : ℂ).re = inner ℝ (ob K i) (ob K j) := by
      change _ = inner ℝ (e K i) (e K j)
      rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [Complex.inner]
    have hr := orthonormal_iff_ite.1 (ob K).orthonormal i j
    apply Complex.ext
    · rw [hre, hr]; split <;> simp
    · rw [him]; split <;> simp
  have hp1 : (span1 K).starProjection v = p1 K v := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
    · unfold p1 span1
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · intro w hw
      unfold span1 at hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        have : inner ℂ (p1 K v) (e K k) = inner ℂ v (e K k) := by
          unfold p1
          rw [horth.inner_left_fintype]
          unfold z
          rw [hHf, inner_conj_symm]
        rw [inner_sub_left, this, sub_self]
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
      | smul a x _ hx => rw [inner_smul_right, hx, mul_zero]
  have h1 : jj K (wmap K v) = (V2 K).starProjection v := by
    unfold jj wmap
    simp [Submodule.coe_orthogonalProjectionOnto_apply]
  rw [h1]
  unfold V2 p2
  rw [Submodule.starProjection_orthogonal_val, hp1]



