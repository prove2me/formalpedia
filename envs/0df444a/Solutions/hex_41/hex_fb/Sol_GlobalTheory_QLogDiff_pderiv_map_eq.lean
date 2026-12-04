-- Prove2me | solution 1 for GlobalTheory.QLogDiff.pderiv_map_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:01:54.706481+00:00
-- url     : https://prove2.me/submissions/e7d8e9d2-7ddc-4044-aee0-e820369259d3

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_0e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PderivSubstChainRuleStatement
import Definitions.hex_8a.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSubstRestrictSumVariablesStatement
import Definitions.hex_f8.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffsInIdealSolutionOfUnipotentSeriesMatrixStatement
import Definitions.hex_e5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QLogDiff
theorem solution {R S σ : Type} [CommRing R] [CommRing S] (h : R →+* S)
    (f : MvPowerSeries σ R) (i : σ) : pderiv S i (map h f) = map h (pderiv R i f) := by
  ext n; simp [coeff_pderiv, coeff_map]
