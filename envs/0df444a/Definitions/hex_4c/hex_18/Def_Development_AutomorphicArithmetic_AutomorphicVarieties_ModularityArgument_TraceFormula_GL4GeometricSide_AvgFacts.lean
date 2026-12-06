-- Prove2me | Definitions.hex_4c.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_AvgFacts
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_AvgFacts
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:22:24.156682+00:00
-- url     : https://prove2.me/theorems/4c1811ae-f3b9-5575-8b78-2eaa957f6edd
-- title:
--   Avg Facts
-- statement:
--   Definitions and structural lemmas for Avg Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/AvgFacts.lean

import Definitions.hex_b3.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_InnerEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD PositivityTheory.Rg.BcB.Desc
open scoped InnerProductSpace ComplexConjugate
namespace UpperTheory.V.Z.GSp4Splitting
section Haar
variable {n : ℕ} [MeasurableSpace (Un n)] [BorelSpace (Un n)] (ν : Measure (Un n)) [ν.IsHaarMeasure]
end Haar
section Abs
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
def IsWk [MeasurableSpace (Un n)] (ν : Measure (Un n)) (σ : Un n →* (V →ₗ[ℂ] V)) (c : Un n → ℂ) (v p : V) : Prop :=
  ∀ w : V, ⟪w, p⟫_ℂ = ∫ κ, c κ * ⟪w, σ κ v⟫_ℂ ∂ν
variable [MeasurableSpace (Un n)] [BorelSpace (Un n)] (ν : Measure (Un n)) [IsFiniteMeasure ν]
  {σ : Un n →* (V →ₗ[ℂ] V)}
end Abs
end UpperTheory.V.Z.GSp4Splitting


