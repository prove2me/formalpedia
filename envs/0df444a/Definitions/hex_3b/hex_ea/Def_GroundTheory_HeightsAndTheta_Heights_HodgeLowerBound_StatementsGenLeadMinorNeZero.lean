-- Prove2me | Definitions.hex_3b.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsGenLeadMinorNeZero
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsGenLeadMinorNeZero
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:08:23.241882+00:00
-- url     : https://prove2.me/theorems/3bea21b9-d322-42c3-b515-c9c9eea032e8
-- title:
--   Statements Gen Lead Minor Ne Zero
-- statement:
--   Definitions and structural lemmas for Statements Gen Lead Minor Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsGenLeadMinorNeZero.lean

import Mathlib
import Definitions.hex_6e.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_GenericMinors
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
def GenLeadMinorNeZero.Statement : Prop :=
  ∀ (F : Type) [Field F] (Ψ : Type) (n : ℕ) (τ : Ψ) (a : Fin (n - 1)), leadMinor (genMatFr F Ψ n τ) a ≠ 0
end GroundTheory.Heights₂.Heights.LowerBoundFree


