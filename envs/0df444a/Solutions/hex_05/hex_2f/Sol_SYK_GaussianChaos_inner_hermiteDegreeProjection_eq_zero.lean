-- Prove2me | solution 1 for SYK.GaussianChaos.inner_hermiteDegreeProjection_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:12:43.879377+00:00
-- url     : https://prove2.me/submissions/6b98879f-1419-4a34-b42f-d98beda3bba1

module
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_02.hex_55.Def_SYK_Probability_GaussianChaos_CoefficientIBP
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Theorems.hex_2c.hex_5e.Thm_SYK_GaussianChaos_mem_multiIndicesOfDegree

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace
open SYK SYK.GaussianChaos
namespace SYK.GaussianChaos
theorem _root_.solution {ι : Type*} [Fintype ι]
    (r s : ℕ) (hrs : r ≠ s)
    (f g : Lp ℝ 2 (gaussianCouplings ι)) :
    ⟪hermiteDegreeProjection r f, hermiteDegreeProjection s g⟫_ℝ = 0 := by
  classical
  simp only [hermiteDegreeProjection, hermiteFiniteProjection,
    inner_sum, sum_inner, real_inner_smul_left, inner_smul_right]
  apply Finset.sum_eq_zero
  intro α hα
  suffices hinner :
      (∑ γ ∈ multiIndicesOfDegree r,
        (⟪hermiteLp γ, f⟫_ℝ / ∏ i, ((γ i).factorial : ℝ)) *
          ⟪hermiteLp γ, hermiteLp α⟫_ℝ) = 0 by
    rw [hinner, mul_zero]
  apply Finset.sum_eq_zero
  intro γ hγ
  have hne : γ ≠ α := by
    intro heq
    have hγr := (mem_multiIndicesOfDegree r γ).mp hγ
    have hαs := (mem_multiIndicesOfDegree s α).mp hα
    exact hrs (hγr.symm.trans (heq ▸ hαs))
  rw [inner_hermiteLp, if_neg hne]
  ring
end SYK.GaussianChaos
