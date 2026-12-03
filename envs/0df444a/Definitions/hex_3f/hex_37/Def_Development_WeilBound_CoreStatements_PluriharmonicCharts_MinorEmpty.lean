-- Prove2me | Definitions.hex_3f.hex_37.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorEmpty
-- name    : Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorEmpty
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T23:30:13.464378+00:00
-- url     : https://prove2.me/theorems/3f378c04-2785-53af-92b1-0b9b8434bea4
-- title:
--   Minor Empty
-- statement:
--   Definitions and structural lemmas for Minor Empty, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorEmpty.lean

import Mathlib
import Definitions.hex_50.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace PositivityTheory.Xgp.c_algsq.LC
open GlobalTheory.CompanionTheory.Ar.PB.CPts
section Pure
variable {N j : ℕ} {a b ca cb : Fin N} {L : Type} [Field L]
def facM {R : Type} [CommRing R] (j : ℕ) (a : Fin N) (h : Matrix (Fin N) (Fin N) R) (i : Fin N) : R :=
  if (i : ℕ) + 1 = j then (if (a : ℕ) < j then minorIJ h (wIdx N j) (wIdx N j) else 1)
  else minorIJ h (omIdx N j) (omIdx N j)
end Pure
section Deg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} (M : FlagModel y Ψ N j) {L : Type} [Field L]
end Deg
end PositivityTheory.Xgp.c_algsq.LC


