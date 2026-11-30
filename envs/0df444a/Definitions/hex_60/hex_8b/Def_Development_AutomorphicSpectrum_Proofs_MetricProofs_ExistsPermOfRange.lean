-- Prove2me | Definitions.hex_60.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsPermOfRange
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsPermOfRange
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T08:54:49.098831+00:00
-- url     : https://prove2.me/theorems/608b3e2d-cb25-47fb-b122-6e33e1443458
-- title:
--   Exists Perm Of Range
-- statement:
--   Definitions and structural lemmas for Exists Perm Of Range, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsPermOfRange.lean

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
namespace GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart
variable {N m : ℕ}
def rowsOf (e : Fin m → Fin N) (r : Fin N) (s : Fin m) : Finset (Fin N) :=
  Finset.univ.image (Function.update e s r)
def coefM (R : Finset (Fin N)) (e : Fin m → Fin N) (ε : Fin N → Fin m → ℂ) (I : Finset (Fin N)) :
    Matrix (Fin N) (Fin N) ℂ :=
  fun r c => if r ∈ R then ∑ s, if c = e s ∧ rowsOf e r s = I then ε r s else 0 else 0
def movM (R : Finset (Fin N)) (e : Fin m → Fin N) (ε : Fin N → Fin m → ℂ) (u : Finset (Fin N) → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  fun r c => if r ∈ R then ∑ s, if c = e s then ε r s * u (rowsOf e r s) else 0 else 0
end GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart


