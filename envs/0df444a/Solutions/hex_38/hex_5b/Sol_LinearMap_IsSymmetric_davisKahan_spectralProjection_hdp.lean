-- Prove2me | solution 1 for LinearMap.IsSymmetric.davisKahan_spectralProjection_hdp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:28:09.99386+00:00
-- url     : https://prove2.me/submissions/d68feb90-1b5f-483d-b112-5b01fae98642

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb
import Theorems.hex_32.hex_06.Thm_LinearMap_IsSymmetric_spectralSubspace_eq_bot_of_forall_eigenvalues_notMem
import Theorems.hex_a3.hex_3a.Thm_LinearMap_IsSymmetric_davisKahan_spectralProjection_centered
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin



set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
variable [FiniteDimensional 𝕜 E]
variable [FiniteDimensional 𝕜 F]
open LinearMap.IsSymmetric
variable {A B : E →ₗ[𝕜] E}
namespace LinearMap.IsSymmetric
theorem _root_.solution {n : ℕ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hn : finrank 𝕜 E = n)
    {I J : Set ℝ} {δ : ℝ} (hI_interval : Set.OrdConnected I) (hδ : 0 < δ)
    (hsep : Set.SeparatedBy δ I J) :
    ‖(hB.spectralProjection hn J).toContinuousLinearMap.comp
        (hA.spectralProjection hn I).toContinuousLinearMap‖ ≤
      ‖(A - B).toContinuousLinearMap‖ / δ := by
  classical
  let S : Finset ℝ :=
    (Finset.univ.filter fun i : Fin n => hA.eigenvalues hn i ∈ I).image
      (fun i : Fin n => hA.eigenvalues hn i)
  by_cases hS : S.Nonempty
  · let a : ℝ := S.min' hS
    let b : ℝ := S.max' hS
    have haS : a ∈ S := by
      simpa [a] using S.min'_mem hS
    have hbS : b ∈ S := by
      simpa [b] using S.max'_mem hS
    have haI : a ∈ I := by
      rcases Finset.mem_image.mp haS with ⟨i, hi, hia⟩
      rw [← hia]
      exact (Finset.mem_filter.mp hi).2
    have hbI : b ∈ I := by
      rcases Finset.mem_image.mp hbS with ⟨i, hi, hib⟩
      rw [← hib]
      exact (Finset.mem_filter.mp hi).2
    have hab : a ≤ b := by
      simpa [a, b] using S.min'_le_max' hS
    have hIcc_subset : Set.Icc a b ⊆ I :=
      hI_interval.out haI hbI
    have hr : 0 ≤ (b - a) / 2 := by
      nlinarith
    refine davisKahan_spectralProjection_centered (A := A) (B := B) (hA := hA)
      (hB := hB) (hn := hn) (I := I) (J := J) (c := (a + b) / 2)
      (r := (b - a) / 2) (δ := δ) hr hδ ?_ ?_
    · intro i hi
      have hiS : hA.eigenvalues hn i ∈ S := by
        exact Finset.mem_image.mpr ⟨i, by simp [hi], rfl⟩
      have hai : a ≤ hA.eigenvalues hn i := by
        simpa [a] using S.min'_le (hA.eigenvalues hn i) hiS
      have hib : hA.eigenvalues hn i ≤ b := by
        simpa [b] using S.le_max' (hA.eigenvalues hn i) hiS
      rw [abs_le]
      constructor <;> nlinarith
    · intro j hj
      let y : ℝ := hB.eigenvalues hn j
      have hleft_sep : δ ≤ |a - y| := hsep haI hj
      have hright_sep : δ ≤ |b - y| := hsep hbI hj
      by_cases hyleft : y < a
      · have hyc : |y - (a + b) / 2| = (a + b) / 2 - y := by
          calc
            |y - (a + b) / 2| = -(y - (a + b) / 2) :=
              abs_of_nonpos (sub_nonpos.mpr (by nlinarith [hyleft.le, hab]))
            _ = (a + b) / 2 - y := by ring
        have hleft_abs : |a - y| = a - y := by
          exact abs_of_nonneg (sub_nonneg.mpr hyleft.le)
        rw [hleft_abs] at hleft_sep
        rw [hyc]
        nlinarith
      · by_cases hyright : b < y
        · have hyc : |y - (a + b) / 2| = y - (a + b) / 2 := by
            exact abs_of_nonneg (sub_nonneg.mpr (by nlinarith [hyright.le, hab]))
          have hright_abs : |b - y| = y - b := by
            calc
              |b - y| = -(b - y) := abs_of_nonpos (sub_nonpos.mpr hyright.le)
              _ = y - b := by ring
          rw [hright_abs] at hright_sep
          rw [hyc]
          nlinarith
        · have hyIcc : y ∈ Set.Icc a b := ⟨le_of_not_gt hyleft, le_of_not_gt hyright⟩
          have hyI : y ∈ I := hIcc_subset hyIcc
          have hzero : δ ≤ |y - y| := hsep hyI hj
          simp at hzero
          nlinarith
  · have hnot : ∀ i : Fin n, hA.eigenvalues hn i ∉ I := by
      intro i hi
      exact hS ⟨hA.eigenvalues hn i,
        Finset.mem_image.mpr ⟨i, by simp [hi], rfl⟩⟩
    have hsub : hA.spectralSubspace hn I = ⊥ :=
      hA.spectralSubspace_eq_bot_of_forall_eigenvalues_notMem hn hnot
    have hPzero : hA.spectralProjection hn I = 0 := by
      ext x
      simp [spectralProjection, hsub]
    have hcomp_zero :
        (hB.spectralProjection hn J).toContinuousLinearMap.comp
            (hA.spectralProjection hn I).toContinuousLinearMap = 0 := by
      ext x
      simp [hPzero]
    rw [hcomp_zero, norm_zero]
    exact div_nonneg (norm_nonneg _) hδ.le
end LinearMap.IsSymmetric
