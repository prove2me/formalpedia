-- Prove2me | Definitions.hex_da.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralMulEqZeroOfCosetIntegralEqZero
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralMulEqZeroOfCosetIntegralEqZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T03:14:06.664939+00:00
-- url     : https://prove2.me/theorems/da72ca91-73b0-5946-b8d5-dde4429ab96c
-- title:
--   Integral Mul Eq Zero Of Coset Integral Eq Zero
-- statement:
--   Definitions and structural lemmas for Integral Mul Eq Zero Of Coset Integral Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralMulEqZeroOfCosetIntegralEqZero.lean

import Mathlib
import Definitions.hex_f4.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ContinuousOfMemCcSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.AutomorphicL2Unitary Topology Set Filter
open scoped Pointwise
noncomputable section
namespace GlobalTheory.CosetIntegralZero
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
def cosetAvg (H : Subgroup G) (ν : Measure H) (ψ : G → ℝ) (g : G) : ℝ :=
  ∫ u : H, ψ ((u : G)⁻¹ * g) ∂ν
end GlobalTheory.CosetIntegralZero


