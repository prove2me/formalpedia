-- Prove2me | solution 1 for SYK.GaussianChaos.mem_multiIndicesOfDegree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:09:12.725585+00:00
-- url     : https://prove2.me/submissions/3c0cd4f8-dbe9-48be-8e0d-972af43b6e8f

module
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_02.hex_55.Def_SYK_Probability_GaussianChaos_CoefficientIBP
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace
open SYK SYK.GaussianChaos
namespace SYK.GaussianChaos
theorem _root_.solution {ι : Type*} [Fintype ι]
    (r : ℕ) (α : ι → ℕ) :
    α ∈ multiIndicesOfDegree r ↔ ∑ i, α i = r := by
  simp [multiIndicesOfDegree]
end SYK.GaussianChaos
