-- Prove2me | Definitions.hex_f4.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveFormNonvanishing
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveFormNonvanishing
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:52:11.292052+00:00
-- url     : https://prove2.me/theorems/f4ef90af-b135-521f-adf1-abaa94d2bd38
-- title:
--   Statements Curve Form Nonvanishing
-- statement:
--   Definitions and structural lemmas for Statements Curve Form Nonvanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsCurveFormNonvanishing.lean

import Mathlib
import Definitions.hex_0e.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveSectionSupLower
import Definitions.hex_f4.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsArith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
def CurveFormNonvanishing.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (d : K → ℕ) (g : MRing ι),
    IsArithVar (mCoordIdeal y) 1 → IsMultiHomog g d → aeval y g ≠ 0 →
      ∀ z ∈ mcPts (mCoordIdeal y), eval z (map (Int.castRingHom ℂ) g) ≠ 0
end
end GroundTheory.Heights₂.Heights.Targets


