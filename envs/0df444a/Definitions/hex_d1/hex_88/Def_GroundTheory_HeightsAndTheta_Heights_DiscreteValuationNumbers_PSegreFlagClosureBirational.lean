-- Prove2me | Definitions.hex_d1.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagClosureBirational
-- name    : GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagClosureBirational
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T09:23:35.048853+00:00
-- url     : https://prove2.me/theorems/d1887697-5e80-4d8d-8a26-0b1c6f50556a
-- title:
--   PSegre Flag Closure Birational
-- statement:
--   Definitions and structural lemmas for PSegre Flag Closure Birational, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagClosureBirational.lean

import Mathlib
import Definitions.hex_f0.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagClosureBirational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
section Lemmas
variable {K : Type*} [Fintype K] {ι : K → Type*} {Ω : Type*} [Field Ω]
  {O : Type*} [CommRing O] [Algebra O Ω] {Φ : Type*} [Field Φ] [Algebra Ω Φ] [Algebra O Φ]
  [IsScalarTower O Ω Φ]
end Lemmas
end
end GroundTheory.Heights₂.Heights.NumbersDVR


