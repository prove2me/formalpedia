-- Prove2me | Definitions.hex_d1.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DenseIntegral
-- name    : GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DenseIntegral
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T08:54:23.677567+00:00
-- url     : https://prove2.me/theorems/d18327eb-fa44-5500-a7bd-8af88548f346
-- title:
--   Dense Integral
-- statement:
--   Definitions and structural lemmas for Dense Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/DenseIntegral.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section
def ClearsDen {s : ℕ} (d : ℕ) (q : MvPolynomial (Fin s) ℚ) : Prop :=
  ∀ μ, ∃ k : ℤ, (d : ℚ) * q.coeff μ = k
end
end GroundTheory.Heights₂.Heights


