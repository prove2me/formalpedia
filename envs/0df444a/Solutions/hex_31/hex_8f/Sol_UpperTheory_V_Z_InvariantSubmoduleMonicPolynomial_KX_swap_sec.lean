-- Prove2me | solution 1 for UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX.swap_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:31:03.240006+00:00
-- url     : https://prove2.me/submissions/2e1959b8-029e-477d-ae59-6b6cfb48e26b

import Mathlib
import Definitions.hex_1c.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_HeightTwoBlocks_ZeroLine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX
namespace UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX
theorem _root_.solution {M U : Type} [TopologicalSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [TopologicalSpace U] [CompactSpace U] [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U]
    (ν : Measure M) [IsFiniteMeasure ν] (lam : Measure U) [IsFiniteMeasure lam] (F : M × U → ℂ) (c : U → ℂ) (W : M → ℂ)
    (hF : Continuous F) (hc : Continuous c) (hW : Continuous W) (B : ℝ) (hB : ∀ m u, ‖F (m, u)‖ * ‖W m‖ ≤ B) :
    ∫ m, conj (∫ u, F (m, u) * c u ∂lam) * W m ∂ν = ∫ u, conj (c u) * ∫ m, conj (F (m, u)) * W m ∂ν ∂lam := by
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hi : Integrable (Function.uncurry fun m u => conj (c u) * (conj (F (m, u)) * W m)) (ν.prod lam) := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (D * B) (ae_of_all _ fun z => ?_)
    simp only [Function.uncurry, norm_mul, RCLike.norm_conj]
    exact mul_le_mul (hD _ trivial) (hB _ _) (by positivity) ((norm_nonneg _).trans (hD z.2 trivial))
  simp only [← integral_const_mul]
  rw [← integral_integral_swap hi]
  refine integral_congr_ae (ae_of_all _ fun m => ?_)
  simp only [← integral_conj, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [map_mul]
  ring
end UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX
