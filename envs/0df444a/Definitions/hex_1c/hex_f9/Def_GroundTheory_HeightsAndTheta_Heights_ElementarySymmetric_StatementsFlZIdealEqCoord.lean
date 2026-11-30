-- Prove2me | Definitions.hex_1c.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsFlZIdealEqCoord
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsFlZIdealEqCoord
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T10:16:57.394372+00:00
-- url     : https://prove2.me/theorems/1cf9b180-03a7-5ad4-947c-4532cd524424
-- title:
--   Statements Fl ZIdeal Eq Coord
-- statement:
--   Definitions and structural lemmas for Statements Fl ZIdeal Eq Coord, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/StatementsFlZIdealEqCoord.lean

import Mathlib
import Definitions.hex_8a.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ImportsAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
def flZIncr (Ψ : Type) (N : ℕ) :
    (Σ q : Ψ × Fin (N - 1), IndefiniteRowSideFullHecke.LowerBoundFree.Nine.FlZBlk Ψ N q) → (Σ q : FlBlock Ψ N, FlIdx Ψ N q) :=
  fun p => ⟨p.1, ⟨p.2.1.orderEmbOfFin p.2.2, (p.2.1.orderEmbOfFin p.2.2).strictMono⟩⟩
def FlZIdealEqCoord.Statement : Prop :=
  ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ),
    IndefiniteRowSideFullHecke.LowerBoundFree.Nine.FlZIdeal Ψ N = mCoordIdeal (fun p => yFl Ψ N (flZIncr Ψ N p))
end GroundTheory.Heights₂.Heights.LowerBoundFree


