-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CuspTransfer.sq_norm_toLp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:09:59.230085+00:00
-- url     : https://prove2.me/submissions/efe4e3c0-4f0c-4231-ae7b-30e8f940a70b

import Mathlib
import Definitions.hex_f4.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousResQ
import Definitions.hex_12.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarMeasureNormOneProductStatement
import Definitions.hex_47.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainSplitCentreProductStatement
import Definitions.hex_78.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralSplitCentreInvariantStatement
import Definitions.hex_e8.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalRestrictMemCuspidalL2Statement
import Definitions.hex_13.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactSupportSplitCentreFactorStatement
import Definitions.hex_a3.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalL2NormOneIsometry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.CuspidalSpectrum
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspTransfer
theorem solution {X : Type*} [MeasurableSpace X] {m : Measure X} {F : X → ℂ} (h : MemLp F 2 m) :
    ENNReal.ofReal (‖h.toLp F‖ ^ 2) = ∫⁻ q, ‖F q‖ₑ ^ 2 ∂m := by
  have h1 := eLpNorm_nnreal_pow_eq_lintegral (f := F) (μ := m) (p := 2) (by norm_num)
  have h2 : ENNReal.ofReal ‖h.toLp F‖ = eLpNorm F 2 m := by
    rw [Lp.norm_toLp, ENNReal.ofReal_toReal h.2.ne]
  rw [ENNReal.ofReal_pow (norm_nonneg _), h2]
  simpa using h1
