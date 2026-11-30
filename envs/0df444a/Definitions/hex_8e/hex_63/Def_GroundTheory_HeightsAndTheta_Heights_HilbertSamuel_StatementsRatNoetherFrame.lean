-- Prove2me | Definitions.hex_8e.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRatNoetherFrame
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRatNoetherFrame
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:53:32.094408+00:00
-- url     : https://prove2.me/theorems/8e6379d8-a902-5e7e-b2aa-dc60049d389b
-- title:
--   Statements Rat Noether Frame
-- statement:
--   Definitions and structural lemmas for Statements Rat Noether Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsRatNoetherFrame.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
def RatNoetherFrame.Statement : Prop :=
  ∀ (D : ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (κ : Type) [Fintype κ] (x : Ix κ → Ω),
    IsArithVar (ι := GlobalTheory κ) (coordIdeal ℤ x) (D + 1) →
    ∃ (B : Matrix (Ix κ) (Ix κ) ℚ) (e : Fin (D + 1) → Ix κ), IsInvMat B ∧ IsRatProjFrame (matAct B x) e
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


