-- Prove2me | Definitions.hex_85.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowDegreeAlgebraFacts
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowDegreeAlgebraFacts
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-30T15:57:34.225979+00:00
-- url     : https://prove2.me/theorems/85796c8a-4a8f-5acb-af7c-f6892b18d49a
-- title:
--   Low Degree Algebra Facts
-- statement:
--   Definitions and structural lemmas for Low Degree Algebra Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LowDegreeAlgebraFacts.lean

import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace GlobalTheory.CompanionTheory.GlLowest
open PositivityTheory.RgDs PositivityTheory.RgDs.K ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
  {L : Fin n → Fin n → Module.End ℂ M} {Φ : M}
def IsRaising (r : List (Fin n × Fin n)) : Prop := ∀ p ∈ r, p.1 < p.2
def raiseSpan (L : Fin n → Fin n → Module.End ℂ M) (Φ : M) : Submodule ℂ M :=
  Submodule.span ℂ {x | ∃ r, IsRaising r ∧ x = lword L r Φ}
def wt (r : List (Fin n × Fin n)) : Fin n → ℝ := (r.map fun p => Formalism.REAL.root p.1 p.2).sum
end GlobalTheory.CompanionTheory.GlLowest


