-- Prove2me | Definitions.hex_ac.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StZeroDimIsolated
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StZeroDimIsolated
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:55:19.616871+00:00
-- url     : https://prove2.me/theorems/ac9d3924-9bb9-4d09-afc9-d683bb79e6cc
-- title:
--   St Zero Dim Isolated
-- statement:
--   Definitions and structural lemmas for St Zero Dim Isolated, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/StZeroDimIsolated.lean

import Mathlib
import Definitions.hex_04.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StCurveNormalisationLength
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
open MvPolynomial ComplexSets Filter Topology
noncomputable section
def ZeroDimIsolated.Statement : Prop :=
  ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ)) (q : Fin n → ℂ),
    ringKrullDim (curveLocalRing I q) ≤ 0 → ∃ N ∈ 𝓝 q, zeroSet I ∩ N ⊆ {q}
end
end GroundTheory.Heights₂.Heights


