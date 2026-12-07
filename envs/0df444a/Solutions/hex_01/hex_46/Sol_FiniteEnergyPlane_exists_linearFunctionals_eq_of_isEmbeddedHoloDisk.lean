-- Prove2me | solution 1 for FiniteEnergyPlane.exists_linearFunctionals_eq_of_isEmbeddedHoloDisk
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-06T18:26:08.246978+00:00
-- url     : https://prove2.me/submissions/7d7321bb-50c3-43c2-8075-c2b8b01c11c5

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_49.hex_41.Thm_FiniteEnergyPlane_exists_supBounded_linearFunctionals_of_linearIndependent
import Theorems.hex_72.hex_3d.Thm_FiniteEnergyPlane_exists_linearizationKernel_subset_span_of_isEmbeddedHoloDisk
import Theorems.hex_11.hex_aa.Thm_FiniteEnergyPlane_eqOn_of_linearFunctionals_eq_of_separating_linearizationKernel



/-! Sketch of `exists_linearFunctionals_eq_of_isEmbeddedHoloDisk` over three published children. -/
namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- The three fields `1 - z²`, `i (1 + z²)`, `i z` are real linearly independent through any linear map
that is injective at `z = 0` and at `z = 1`. -/
lemma LFI_mobius_indep (D : ℂ → ℂ →L[ℝ] V 1) (h0 : Function.Injective (D 0))
    (h1 : Function.Injective (D 1)) (a : Fin 3 → ℝ)
    (ha : ∀ z ∈ closedBall (0 : ℂ) 1, ∑ j, a j •
      ![fun z => D z (1 - z ^ 2), fun z => D z (Complex.I * (1 + z ^ 2)),
        fun z => D z (Complex.I * z)] j z = 0) : a = 0 := by
  have key : ∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (D z) →
      a 0 • (1 - z ^ 2) + a 1 • (Complex.I * (1 + z ^ 2)) + a 2 • (Complex.I * z) = 0 := by
    intro z hz hinj
    apply hinj
    have := ha z hz
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at this
    rw [map_zero, map_add, map_add, map_smul, map_smul, map_smul]
    simpa using this
  have e0 := key 0 (by simp) h0
  have e1 := key 1 (by simp) h1
  have r0 := congrArg Complex.re e0
  have i0 := congrArg Complex.im e0
  have i1 := congrArg Complex.im e1
  simp [Complex.smul_re, Complex.smul_im] at r0 i0 i1
  have h2 : a 2 = 0 := by norm_num at i1; linarith
  ext j
  fin_cases j
  · simpa using r0
  · simpa using i0
  · simpa using h2

theorem exists_linearFunctionals_eq_of_isEmbeddedHoloDisk_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (r : ℝ) (hr : r < ρ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (ball 0 r) u) :
    ∃ (δ C : ℝ) (ℓ : Fin 4 → (ℂ → V 1) →ₗ[ℝ] ℝ), 0 < δ ∧
      (∀ i (f : ℂ → V 1) (b : ℝ), (∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ b) → |ℓ i f| ≤ C * b) ∧
      (Matrix.of fun i j : Fin 3 => ℓ (Fin.castSucc i) (fun z => fderivWithin ℝ u (closedBall 0 1) z
        (![fun z => 1 - z ^ 2, fun z => Complex.I * (1 + z ^ 2), fun z => Complex.I * z] j z))).det ≠
        0 ∧
      ∀ w w' : ℂ → V 1, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) w →
        IsEmbeddedHoloDisk H J e z₀ (ball 0 r) w' →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u z‖ ≤ δ ∧
          ‖fderivWithin ℝ w (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w' z - u z‖ ≤ δ ∧
          ‖fderivWithin ℝ w' (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
        (∀ i, ℓ i w = ℓ i w') → ∀ z ∈ closedBall (0 : ℂ) 1, w z = w' z := by
  obtain ⟨c₀, hc₀⟩ := hu.1.2.2.2.2.2
  set D : ℂ → ℂ →L[ℝ] V 1 := fun z => fderivWithin ℝ u (closedBall 0 1) z with hD
  obtain ⟨κ₃, hspan⟩ := exists_linearizationKernel_subset_span_of_isEmbeddedHoloDisk H hH J hJ e ρ
    he z₀ r hr hz₀ u hu c₀ hc₀
  set F : Fin 4 → ℂ → V 1 := ![fun z => D z (1 - z ^ 2), fun z => D z (Complex.I * (1 + z ^ 2)),
    fun z => D z (Complex.I * z), κ₃] with hF
  have hinj : ∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (D z) := fun z hz =>
    hu.2.2 z (by simpa using hz)
  have hindep : ∀ a : Fin 3 → ℝ,
      (∀ z ∈ closedBall (0 : ℂ) 1, ∑ j, a j • F (Fin.castSucc j) z = 0) → a = 0 := by
    intro a ha
    refine LFI_mobius_indep D (hinj 0 (by simp)) (hinj 1 (by simp)) a fun z hz => ?_
    have := ha z hz
    simpa [Fin.sum_univ_three, hF] using this
  obtain ⟨C, ℓ, hℓ, hdet, hsepF⟩ :=
    exists_supBounded_linearFunctionals_of_linearIndependent (closedBall (0 : ℂ) 1) F hindep
  have hsep : ∀ κ : ℂ → V 1, ContDiffOn ℝ ∞ κ (closedBall 0 1) →
      (∀ t, κ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) →
      (∀ z ∈ ball (0 : ℂ) 1,
        deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J) (u + τ • κ) z) 0 = 0) →
      (∀ i, ℓ i κ = 0) → ∀ z ∈ closedBall (0 : ℂ) 1, κ z = 0 := by
    intro κ hκ hκb hκL hℓκ
    obtain ⟨a, ha⟩ := hspan κ hκ hκb hκL
    have haF : ∀ z ∈ closedBall (0 : ℂ) 1, κ z = ∑ j, a j • F j z := fun z hz => by
      rw [ha z hz]
    have hℓeq : ∀ i, ℓ i (∑ j, a j • F j) = 0 := by
      intro i
      have hb : ∀ z ∈ closedBall (0 : ℂ) 1, ‖(κ - ∑ j, a j • F j) z‖ ≤ 0 := fun z hz => by
        simp [Finset.sum_apply, haF z hz]
      have h1 := hℓ i _ 0 hb
      rw [mul_zero, abs_nonpos_iff, map_sub, hℓκ i, zero_sub, neg_eq_zero] at h1
      exact h1
    intro z hz
    have := hsepF a hℓeq z hz
    rw [haF z hz]
    simpa [Finset.sum_apply] using this
  obtain ⟨δ, hδ, hK⟩ :=
    eqOn_of_linearFunctionals_eq_of_separating_linearizationKernel H hH J hJ e ρ he z₀ r hr hz₀ u
      hu c₀ hc₀ C ℓ hℓ hsep
  refine ⟨δ, C, ℓ, hδ, hℓ, ?_, hK⟩
  convert hdet using 2
  ext i j
  fin_cases j <;> rfl

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (r : ℝ) (hr : r < ρ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (ball 0 r) u) :
    ∃ (δ C : ℝ) (ℓ : Fin 4 → (ℂ → V 1) →ₗ[ℝ] ℝ), 0 < δ ∧
      (∀ i (f : ℂ → V 1) (b : ℝ), (∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ b) → |ℓ i f| ≤ C * b) ∧
      (Matrix.of fun i j : Fin 3 => ℓ (Fin.castSucc i) (fun z => fderivWithin ℝ u (closedBall 0 1) z
        (![fun z => 1 - z ^ 2, fun z => Complex.I * (1 + z ^ 2), fun z => Complex.I * z] j z))).det ≠
        0 ∧
      ∀ w w' : ℂ → V 1, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) w →
        IsEmbeddedHoloDisk H J e z₀ (ball 0 r) w' →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u z‖ ≤ δ ∧
          ‖fderivWithin ℝ w (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w' z - u z‖ ≤ δ ∧
          ‖fderivWithin ℝ w' (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
        (∀ i, ℓ i w = ℓ i w') → ∀ z ∈ closedBall (0 : ℂ) 1, w z = w' z :=
  exists_linearFunctionals_eq_of_isEmbeddedHoloDisk_aux H hH J hJ e ρ he z₀ r hr hz₀ u hu
