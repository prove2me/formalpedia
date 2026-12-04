-- Prove2me | Definitions.hex_3c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNormTheta2TailLeOfLeOne
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNormTheta2TailLeOfLeOne
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T21:09:41.464306+00:00
-- url     : https://prove2.me/theorems/3ca53b66-0553-564b-855c-005c2037b7f6
-- title:
--   Exists Norm Theta2 Tail Le Of Le One
-- statement:
--   Definitions and structural lemmas for Exists Norm Theta2 Tail Le Of Le One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsNormTheta2TailLeOfLeOne.lean

import Mathlib
import Definitions.hex_a5.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormLeNormInfCModuleSectionMul
import Definitions.hex_9c.hex_b3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_RankOneEisenstein_Theta2Integral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap ContDiff
open PositivityTheory.EisRk1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Adele2 GroundTheory.Automorphic.GodementSection IdeleGroup
namespace GlobalTheory.CompanionTheory.EisRk1
section Majorant
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
end Majorant
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
variable {K : Type _} [Field K] [NumberField K]
noncomputable def contragredient (h : GL (Fin 2) 𝔸[K]) : GL (Fin 2) 𝔸[K] :=
  ⟨((h⁻¹ : GL (Fin 2) 𝔸[K]) : Matrix (Fin 2) (Fin 2) 𝔸[K])ᵀ,
    (h : Matrix (Fin 2) (Fin 2) 𝔸[K])ᵀ,
    by rw [← transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, transpose_one],
    by rw [← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, transpose_one]⟩
end GlobalTheory.CompanionTheory.EisRk1


