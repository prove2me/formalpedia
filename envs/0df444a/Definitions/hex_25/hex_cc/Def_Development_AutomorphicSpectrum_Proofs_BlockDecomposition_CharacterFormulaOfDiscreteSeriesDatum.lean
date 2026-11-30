-- Prove2me | Definitions.hex_25.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterFormulaOfDiscreteSeriesDatum
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterFormulaOfDiscreteSeriesDatum
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-30T16:43:26.698155+00:00
-- url     : https://prove2.me/theorems/25cc5bf7-196d-521a-9a8a-4417092c7c64
-- title:
--   Character Formula Of Discrete Series Datum
-- statement:
--   Definitions and structural lemmas for Character Formula Of Discrete Series Datum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterFormulaOfDiscreteSeriesDatum.lean

import Mathlib
import Definitions.hex_78.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_DiscreteSeriesHilbert_StepSqInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Filter Topology
namespace GlobalTheory.CompanionTheory.Hilb
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.RgDs.Hilb
variable {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}
end GlobalTheory.CompanionTheory.Hilb


