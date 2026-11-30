-- Prove2me | Definitions.hex_84.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefPlusAmpleDegree
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefPlusAmpleDegree
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:37:22.066192+00:00
-- url     : https://prove2.me/theorems/84b5f437-f6fa-43bf-bfd1-f8a63f71eb86
-- title:
--   Statements Nef Plus Ample Degree
-- statement:
--   Definitions and structural lemmas for Statements Nef Plus Ample Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsNefPlusAmpleDegree.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
import Definitions.hex_a2.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftDegreePolynomial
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory
noncomputable section
def NefPlusAmpleDegree.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (D : ℕ) (a : K → ℤ),
    IsArithVar P (D + 1) → NefOnGenericDeg P a →
    ∀ q : ℕ, 0 < genDeg P D ((q : ℤ) • a + 1)
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


