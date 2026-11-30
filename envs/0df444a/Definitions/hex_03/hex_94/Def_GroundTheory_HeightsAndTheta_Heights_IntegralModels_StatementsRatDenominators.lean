-- Prove2me | Definitions.hex_03.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsRatDenominators
-- name    : GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsRatDenominators
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:47:47.720911+00:00
-- url     : https://prove2.me/theorems/0394d951-4e4f-4ba3-932d-32787c65a453
-- title:
--   Statements Rat Denominators
-- statement:
--   Definitions and structural lemmas for Statements Rat Denominators, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/StatementsRatDenominators.lean

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Model
open CategoryTheory AlgebraicGeometry
noncomputable section
def RatDenominators.Statement : Prop :=
  ∀ (X : Scheme.{0}) (f : X ⟶ SpecZ) (U : X.Opens), IsAffineOpen U →
    ∀ b : Γ(baseChange f ℚ, baseChangeMap f ℚ ⁻¹ᵁ U),
      ∃ N : ℕ, 0 < N ∧ ∃ c : Γ(X, U), (baseChangeMap f ℚ).app U c = N • b
end
end GroundTheory.Heights₂.Heights.Model


