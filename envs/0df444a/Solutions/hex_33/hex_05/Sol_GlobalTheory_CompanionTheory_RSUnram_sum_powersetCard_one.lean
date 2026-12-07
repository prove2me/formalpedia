-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSUnram.sum_powersetCard_one
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-06T09:04:55.547637+00:00
-- url     : https://prove2.me/submissions/9eb6e47d-a497-4b1f-9b9f-422cf63b8ff7

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_d2.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnramifiedCharacterEquivariance
import Definitions.hex_06.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnramifiedDiagonalAction
import Definitions.hex_32.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnramifiedGaugeEstimate
import Definitions.hex_30.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumRangeEsymmLMulSchur
import Definitions.hex_50.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedRankinSelbergLocalFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSUnram
theorem solution (z : Fin 2 → ℂ) :
    ∑ S ∈ (Finset.univ : Finset (Fin 2)).powersetCard 1, ∏ i ∈ S, z i = z 0 + z 1 := by
  rw [Finset.powersetCard_one]
  simp [Fin.sum_univ_two]
