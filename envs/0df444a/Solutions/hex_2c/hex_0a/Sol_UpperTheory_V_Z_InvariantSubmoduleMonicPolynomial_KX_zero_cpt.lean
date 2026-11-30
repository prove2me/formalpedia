-- Prove2me | solution 1 for UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX.zero_cpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:31:11.309795+00:00
-- url     : https://prove2.me/submissions/4d0cb6c7-b3f8-44c7-a060-17f04ec649ba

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
theorem _root_.solution {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    [ν.IsOpenPosMeasure] {h : Y → ℂ} (hc : Continuous h) (h0 : ∫ y, conj (h y) * h y ∂ν = 0) (y : Y) : h y = 0 := by
  by_contra hy
  simp only [← Complex.normSq_eq_conj_mul_self] at h0
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at h0
  exact ne_of_gt (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := y) (f := fun y => Complex.normSq (h y))
    (Complex.continuous_normSq.comp hc)
    (HasCompactSupport.of_compactSpace _) (fun t => Complex.normSq_nonneg _) (by simpa using hy)) h0
end UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX
