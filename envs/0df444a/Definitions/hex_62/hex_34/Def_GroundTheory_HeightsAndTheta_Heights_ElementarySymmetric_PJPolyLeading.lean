-- Prove2me | Definitions.hex_62.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PJPolyLeading
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PJPolyLeading
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:11:30.300495+00:00
-- url     : https://prove2.me/theorems/6234f9c0-cd8e-5c20-939e-5d25e864b610
-- title:
--   PJPoly Leading
-- statement:
--   Definitions and structural lemmas for PJPoly Leading, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PJPolyLeading.lean

import Mathlib
import Definitions.hex_0c.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_JPolyLeading
import Definitions.hex_99.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PJQExpansion
import Definitions.hex_47.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PLevelOneQExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
open UpperHalfPlane ModularForm GroundTheory.Global.Elliptic Polynomial Filter Topology
noncomputable section
def JPolyLeading.homog (Q : ℤ[X]) (p : ℂ × ℂ) : ℂ :=
  ∑ i ∈ Finset.range (Q.natDegree + 1), (Q.coeff i : ℂ) * p.1 ^ i * p.2 ^ (Q.natDegree - i)
end
end GroundTheory.Heights₂.Heights.ChowlaSelberg


