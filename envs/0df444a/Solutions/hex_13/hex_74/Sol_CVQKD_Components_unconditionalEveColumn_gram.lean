-- Prove2me | solution 1 for CVQKD.Components.unconditionalEveColumn_gram
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:42:10.645717+00:00
-- url     : https://prove2.me/submissions/9b5c1582-242f-4601-a8f4-fef8821b8661

import Definitions.hex_e6.hex_ad.Def_CVQKD_Components_ActualABKernel
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_e5.hex_18.Def_CVQKD_Components_MarginalFields
import Definitions.hex_c0.hex_48.Def_CVQKD_Components_OneCopyUnconditionalSpectrum
import Definitions.hex_49.hex_bb.Def_CVQKD_Components_RetainedDensity
import Definitions.hex_e7.hex_b8.Def_CVQKD_Components_Squeezing
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_8a.hex_25.Def_CVQKD_Components_TwoModeSpace
import Definitions.hex_b1.hex_f2.Def_CVQKD_Components_TwoModeThermal
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Theorems.hex_9e.hex_3b.Thm_CVQKD_Components_actualABMarginal_squeezedBasis_eigen
import Theorems.hex_33.hex_42.Thm_CVQKD_Purification_pureHonestMarginal_inner

noncomputable section

/-! The actual unconditional one-copy Eve spectrum. The opposite marginal is
identified by full optical resolution; strictly zero columns are removed before
normalization, and no statement equates the two full kernel multiplicities. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem solution (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (j k : ℕ × ℕ) :
    inner ℂ (unconditionalEveColumn Λ j) (unconditionalEveColumn Λ k) =
      if j = k then (unconditionalWeight Λ j : ℂ) else 0 := by
  rw [unconditionalEveColumn, unconditionalEveColumn, ← pureHonestMarginal_inner]
  change inner ℂ
    (squeezing (unconditionalSqueezing Λ) (unconditionalSqueezing_norm_lt_one Λ hΛ) (twoModeBasis k))
    (operator (actualABMarginal Λ)
      (squeezing (unconditionalSqueezing Λ) (unconditionalSqueezing_norm_lt_one Λ hΛ) (twoModeBasis j))) = _
  rw [actualABMarginal_squeezedBasis_eigen Λ hΛ, inner_smul_right,
    (squeezing (unconditionalSqueezing Λ) (unconditionalSqueezing_norm_lt_one Λ hΛ)).inner_map_map,
    twoModeBasis_inner]
  by_cases hj : j = k
  · subst j; simp [unconditionalWeight]
  · simp only [if_neg hj, if_neg (Ne.symm hj), mul_zero]
