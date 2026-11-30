-- Prove2me | Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPotentialBlockDecomposition
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPotentialBlockDecomposition
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T08:51:04.42724+00:00
-- url     : https://prove2.me/theorems/35789de7-fbce-51c4-aaf5-3c803029852d
-- title:
--   Flag Potential Block Decomposition
-- statement:
--   Definitions and structural lemmas for Flag Potential Block Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagPotentialBlockDecomposition.lean

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.StepBlock
variable {N : ℕ}
abbrev sq (T : Matrix (Fin N) (Fin N) ℂ) (P : Fin N → Prop) : Matrix {a // P a} {a // P a} ℂ :=
  T.submatrix Subtype.val Subtype.val
def sd (T : Matrix (Fin N) (Fin N) ℂ) (P : Fin N → Prop) [DecidablePred P] : ℂ := (sq T P).det
end GlobalTheory.CompanionTheory.Ar.PB.StepBlock
namespace GlobalTheory.CompanionTheory.Ar.PB.StepBlock
variable {N : ℕ}
abbrev Lt (k : ℕ) : Fin N → Prop := fun a => (a : ℕ) < k
abbrev Ge (k : ℕ) : Fin N → Prop := fun a => k ≤ (a : ℕ)
abbrev Seg (k l : ℕ) : Fin N → Prop := fun a => k ≤ (a : ℕ) ∧ (a : ℕ) < l
end GlobalTheory.CompanionTheory.Ar.PB.StepBlock
namespace GlobalTheory.CompanionTheory.Ar.PB
end GlobalTheory.CompanionTheory.Ar.PB


