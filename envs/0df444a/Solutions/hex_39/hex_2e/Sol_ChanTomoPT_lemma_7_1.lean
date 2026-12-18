-- Prove2me | solution 1 for ChanTomoPT.lemma_7_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:24:52.515586+00:00
-- url     : https://prove2.me/submissions/aa1b2348-cb1d-48b6-bf90-3b2d56bff5a3

import Mathlib
import Definitions.hex_8c.hex_4f.Def_ChanTomoPT_matrixNorms

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Matrix MeasureTheory
open scoped ComplexOrder
open ChanTomoPT

namespace CT71

lemma trace_cfc_le {m : ℕ} (Y : Matrix (Fin m) (Fin m) ℂ) (hY : Y.IsHermitian) :
    (Matrix.trace (cfc (fun x : ℝ => x⁻¹ * x) Y)).re ≤ m := by
  rw [hY.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
  have hU : (star (hY.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)) *
      (hY.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) = 1 :=
    Unitary.star_mul_self_of_mem hY.eigenvectorUnitary.2
  rw [hU, one_mul, Matrix.trace_diagonal]
  rw [Complex.re_sum]
  calc ∑ i, ((RCLike.ofReal ∘ (fun x : ℝ => x⁻¹ * x) ∘ hY.eigenvalues) i : ℂ).re
      ≤ ∑ _i : Fin m, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        simp only [Function.comp_apply]
        rw [show ((RCLike.ofReal ((hY.eigenvalues i)⁻¹ * hY.eigenvalues i) : ℂ)).re =
          (hY.eigenvalues i)⁻¹ * hY.eigenvalues i from by simp]
        by_cases h : hY.eigenvalues i = 0
        · rw [h]; simp
        · rw [inv_mul_cancel₀ h]
    _ = m := by simp

/-- Entrywise integrals commute with constant left and right multiplication. -/
lemma of_integral_mul {G : Type} [MeasurableSpace G] (μ : Measure G) {m : ℕ}
    (F : G → Matrix (Fin m) (Fin m) ℂ) (hF : ∀ i j, Integrable (fun g => F g i j) μ)
    (A B : Matrix (Fin m) (Fin m) ℂ) :
    A * (Matrix.of fun i j => ∫ g, F g i j ∂μ) * B =
      Matrix.of fun i j => ∫ g, (A * F g * B) i j ∂μ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply]
  symm
  rw [integral_finset_sum _ (fun l _ => Integrable.mul_const
    (integrable_finset_sum _ (fun k _ => (hF k l).const_mul _)) _)]
  apply Finset.sum_congr rfl
  intro l _
  rw [integral_mul_const, integral_finset_sum _ (fun k _ => (hF k l).const_mul _)]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_const_mul]

end CT71

open CT71 in
theorem solution {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {m : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin m) ℂ)
    (hρ : Continuous fun g => ((ρ g : Matrix.unitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ))
    (X : Matrix (Fin m) (Fin m) ℂ) (hX : X.PosSemidef) :
    (Matrix.trace (herPinv (Matrix.of fun i j => ∫ g, (((ρ g : Matrix.unitaryGroup (Fin m) ℂ) :
        Matrix (Fin m) (Fin m) ℂ) * X * star ((ρ g : Matrix.unitaryGroup (Fin m) ℂ) :
          Matrix (Fin m) (Fin m) ℂ)) i j ∂μ) * X)).re ≤ m := by
  obtain ⟨U, hUdef⟩ : ∃ U : G → Matrix (Fin m) (Fin m) ℂ,
      U = fun g => ((ρ g : Matrix.unitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) := ⟨_, rfl⟩
  have hUmul : ∀ g h, U (g * h) = U g * U h := by
    intro g h; rw [hUdef]; simp only [map_mul, Submonoid.coe_mul]
  have hUsu : ∀ g, star (U g) * U g = 1 := fun g => by
    rw [hUdef]; exact Unitary.star_mul_self_of_mem (ρ g).2
  obtain ⟨F, hFdef⟩ : ∃ F : G → Matrix (Fin m) (Fin m) ℂ,
      F = fun g => U g * X * star (U g) := ⟨_, rfl⟩
  have hgoal : (Matrix.of fun i j => ∫ g, (((ρ g : Matrix.unitaryGroup (Fin m) ℂ) :
        Matrix (Fin m) (Fin m) ℂ) * X * star ((ρ g : Matrix.unitaryGroup (Fin m) ℂ) :
          Matrix (Fin m) (Fin m) ℂ)) i j ∂μ) = Matrix.of fun i j => ∫ g, F g i j ∂μ := by
    rw [hFdef, hUdef]
  rw [hgoal]
  have hcont : Continuous F := by
    have h1 : Continuous U := by rw [hUdef]; exact hρ
    rw [hFdef]
    exact (h1.matrix_mul continuous_const).matrix_mul (continuous_star.comp h1)
  have hint : ∀ i j, Integrable (fun g => F g i j) μ := by
    intro i j
    have hc : Continuous fun g => F g i j :=
      (continuous_apply j).comp ((continuous_apply i).comp hcont)
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact Integrable.of_bound hc.aestronglyMeasurable C
      (Filter.Eventually.of_forall (fun x => hC x (Set.mem_univ x)))
  obtain ⟨Y, hYdef⟩ : ∃ Y : Matrix (Fin m) (Fin m) ℂ,
      Y = Matrix.of fun i j => ∫ g, F g i j ∂μ := ⟨_, rfl⟩
  rw [← hYdef]
  -- Y is Hermitian
  have hFherm : ∀ g, (F g).IsHermitian := by
    intro g
    rw [hFdef]
    show (U g * X * star (U g))ᴴ = U g * X * star (U g)
    rw [conjTranspose_mul, conjTranspose_mul, star_eq_conjTranspose,
      conjTranspose_conjTranspose, hX.isHermitian.eq, Matrix.mul_assoc]
  have hYherm : Y.IsHermitian := by
    rw [hYdef]
    ext i j
    simp only [conjTranspose_apply, of_apply]
    rw [show star (∫ g, F g j i ∂μ) = (starRingEnd ℂ) (∫ g, F g j i ∂μ) from rfl,
      ← integral_conj]
    congr 1
    ext g
    have := congrFun (congrFun (hFherm g) i) j
    rw [conjTranspose_apply] at this
    exact this
  -- invariance
  have hinv : ∀ h, U h * Y * star (U h) = Y := by
    intro h
    rw [hYdef, of_integral_mul μ F hint]
    ext i j
    simp only [of_apply]
    have : ∀ g, (U h * F g * star (U h)) i j = F (h * g) i j := by
      intro g
      rw [hFdef]
      simp only [hUmul, star_mul, Matrix.mul_assoc]
    simp only [this]
    exact integral_mul_left_eq_self (fun g => F g i j) h
  have hcomm : ∀ h, Commute Y (U h) := by
    intro h
    have e := hinv h
    show Y * U h = U h * Y
    calc Y * U h = U h * Y * star (U h) * U h := by rw [e]
      _ = U h * Y := by rw [Matrix.mul_assoc (U h * Y), hUsu, Matrix.mul_one]
  obtain ⟨P, hPdef⟩ : ∃ P, P = herPinv Y := ⟨_, rfl⟩
  rw [← hPdef]
  have hPcomm : ∀ h, Commute P (U h) := fun h => by
    rw [hPdef]; exact (hcomm h).cfc_real _
  -- the trace identity
  have htr : Matrix.trace (P * X) = Matrix.trace (P * Y) := by
    have e1 : P * Y = Matrix.of fun i j => ∫ g, (P * F g) i j ∂μ := by
      have := of_integral_mul μ F hint P 1
      simp only [Matrix.mul_one] at this
      rw [hYdef]
      exact this
    have e2 : ∀ g, Matrix.trace (P * F g) = Matrix.trace (P * X) := by
      intro g
      have hconj : star (U g) * P * U g = P := by
        rw [Matrix.mul_assoc, (hPcomm g).eq, ← Matrix.mul_assoc, hUsu, Matrix.one_mul]
      rw [hFdef]
      show Matrix.trace (P * (U g * X * star (U g))) = Matrix.trace (P * X)
      rw [show P * (U g * X * star (U g)) = (P * U g * X) * star (U g) by
          simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm,
        show star (U g) * (P * U g * X) = star (U g) * P * U g * X by simp only [Matrix.mul_assoc],
        hconj]
    rw [e1]
    simp only [Matrix.trace, Matrix.diag, of_apply]
    rw [← integral_finset_sum]
    · have : ∀ g, ∑ i, (P * F g) i i = Matrix.trace (P * X) := fun g => e2 g
      have hr : μ.real Set.univ = 1 := by simp [Measure.real, measure_univ]
      simp only [this, integral_const, hr, one_smul]
      rfl
    · intro i _
      simp only [Matrix.mul_apply]
      exact integrable_finset_sum _ (fun k _ => (hint k i).const_mul _)
  rw [htr]
  have hspec : (spectrum ℝ Y).Finite := by
    rw [hYherm.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  have hPY : P * Y = cfc (fun x : ℝ => x⁻¹ * x) Y := by
    rw [cfc_mul (fun x : ℝ => x⁻¹) (fun x : ℝ => x) Y (hspec.continuousOn _)
      (hspec.continuousOn _), cfc_id' ℝ Y hYherm.isSelfAdjoint, hPdef]
    rfl
  rw [hPY]
  exact trace_cfc_le Y hYherm
