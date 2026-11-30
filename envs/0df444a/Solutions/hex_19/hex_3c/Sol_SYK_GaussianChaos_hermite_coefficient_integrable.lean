-- Prove2me | solution 1 for SYK.GaussianChaos.hermite_coefficient_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:12:21.595575+00:00
-- url     : https://prove2.me/submissions/6a43a81d-fc20-4b13-b9e9-1d66228c0a69

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Theorems.hex_bb.hex_5d.Thm_SYK_GaussianChaos_contDiff_partialList
public import Theorems.hex_04.hex_77.Thm_SYK_GaussianChaos_integrable_of_euclidean_expBound
public import Theorems.hex_9c.hex_e0.Thm_SYK_GaussianChaos_multiIndexList_length
public import Theorems.hex_bf.hex_7a.Thm_SYK_GaussianChaos_integrable_hermiteMulti_mul_of_expGrowth

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace SYK.GaussianChaos
theorem _root_.solution (α : ι → ℕ)
    {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ (↑(∑ i : ι, α i)) f)
    (hgrowth : ∀ η : ι → ℕ, η ≤ α → ∃ C : ℝ, 0 < C ∧ ∀ g,
      |partialMulti η f g| ≤
        C * Real.exp (C * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖)) :
    Integrable (fun g => hermiteMulti α g * f g) (gaussianCouplings ι) ∧
      Integrable (partialMulti α f) (gaussianCouplings ι) := by
  obtain ⟨C₀, hC₀, h₀⟩ := hgrowth 0 (by simp)
  have hzero : partialMulti (0 : ι → ℕ) f = f := by
    have hnil : ∀ l : List ι, l.flatMap (fun _ => ([] : List ι)) = [] := by
      intro l
      induction l with
      | nil => rfl
      | cons _ l ih => simp [ih]
    simp [partialMulti, multiIndexList, hnil, partialList]
  rw [hzero] at h₀
  obtain ⟨C, hC, hb⟩ := hgrowth α le_rfl
  have hd : Continuous (partialMulti α f) := by
    apply (contDiff_partialList (multiIndexList α) 0 _).continuous
    simpa [multiIndexList_length] using hf
  exact ⟨integrable_hermiteMulti_mul_of_expGrowth α hf.continuous C₀ hC₀.le h₀,
    integrable_of_euclidean_expBound _ hd C C hC.le hC.le hb⟩
end SYK.GaussianChaos
