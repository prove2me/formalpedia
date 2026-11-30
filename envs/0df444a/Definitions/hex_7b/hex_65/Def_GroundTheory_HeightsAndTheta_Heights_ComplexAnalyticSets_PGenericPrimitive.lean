-- Prove2me | Definitions.hex_7b.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PGenericPrimitive
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PGenericPrimitive
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T23:46:34.432768+00:00
-- url     : https://prove2.me/theorems/7b65568b-b99e-4ff7-9494-b52352645528
-- title:
--   PGeneric Primitive
-- statement:
--   Definitions and structural lemmas for PGeneric Primitive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PGenericPrimitive.lean

import Mathlib
import Definitions.hex_2a.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StGenericPrimitive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.ComplexSets
noncomputable section
open MvPolynomial
def linearFormPoly {k : Type*} [Field k] {n : ℕ} (φ : (Fin n → k) →ₗ[k] k) : MvPolynomial (Fin n) k :=
  ∑ j, C (φ (Pi.single j 1)) * X j
end
end GroundTheory.Heights₂.Heights.ComplexSets


