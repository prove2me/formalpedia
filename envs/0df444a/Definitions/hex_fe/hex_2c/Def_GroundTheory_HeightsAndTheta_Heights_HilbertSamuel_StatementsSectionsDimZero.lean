-- Prove2me | Definitions.hex_fe.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionsDimZero
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionsDimZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:36:43.648845+00:00
-- url     : https://prove2.me/theorems/fe2cb21d-ceae-533f-ac95-611d8ff0e013
-- title:
--   Statements Sections Dim Zero
-- statement:
--   Definitions and structural lemmas for Statements Sections Dim Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsSectionsDimZero.lean

import Mathlib
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
import Definitions.hex_ba.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_CoordCurveDegree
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
def SectionsDimZero.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [CharZero Ω]
    (y : (Σ k, ι k) → Ω) (a : K → ℤ) (n : ℕ),
    IsArithVar (mCoordIdeal y) 1 →
      (Module.finrank ℚ (chartLatQ y a n) : ℤ) = genDeg (mCoordIdeal y) 0 a
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


