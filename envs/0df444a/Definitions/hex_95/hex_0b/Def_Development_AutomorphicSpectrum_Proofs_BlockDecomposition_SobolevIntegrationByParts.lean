-- Prove2me | Definitions.hex_95.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevIntegrationByParts
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevIntegrationByParts
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T00:34:10.032058+00:00
-- url     : https://prove2.me/theorems/950b6c83-0c96-5828-9b57-0d14761d8651
-- title:
--   Sobolev Integration By Parts
-- statement:
--   Definitions and structural lemmas for Sobolev Integration By Parts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SobolevIntegrationByParts.lean

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_26.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOfContinuousOn
import Theorems.hex_2e.hex_f2.Thm_GlobalTheory_CompanionTheory_WeightIbp_isOpen_invertible
import Theorems.hex_75.hex_0e.Thm_GlobalTheory_CompanionTheory_WeightIbp_val_mem_invertible
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_CompanionTheory_WeightIbp_weight_ibp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
namespace GlobalTheory.CompanionTheory.FcCalc.Ibp
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open GlobalTheory.CompanionTheory.WeightIbp (isOpen_invertible val_mem_invertible weight_ibp)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
def psi (t : ℝ) : ℝ := Real.smoothTransition (2 - t)
def chi (R : ℝ) (y : Mat n) : ℝ := psi (R⁻¹ * lg y)
section Lim
variable [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n))
end Lim
section Pair
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable [MeasurableSpace (G n)] [BorelSpace (G n)] {μ : Measure (G n)}
end Pair
end GlobalTheory.CompanionTheory.FcCalc.Ibp


