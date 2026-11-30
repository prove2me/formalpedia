-- Prove2me | Definitions.hex_a1.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransferStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransferStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-30T15:57:01.583313+00:00
-- url     : https://prove2.me/theorems/a19f2684-3da4-5a39-9aba-6eb943a66ebe
-- title:
--   Transfer Statement
-- statement:
--   Definitions and structural lemmas for Transfer Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TransferStatement.lean

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_b5.hex_6d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_Transfer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix Topology
open scoped InnerProductSpace
namespace GlobalTheory.CompanionTheory.RgKeyTransfer
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.Lap.LemK PositivityTheory.RgDs.K
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
def lwM (D : List (Matrix (Fin n) (Fin n) ℂ)) (F : Matrix (Fin n) (Fin n) ℂ → ℂ) :
    Matrix (Fin n) (Fin n) ℂ → ℂ :=
  D.foldr lop F
variable {ε : Fin n → Bool} {Λ : Fin n → ℝ}
end GlobalTheory.CompanionTheory.RgKeyTransfer


