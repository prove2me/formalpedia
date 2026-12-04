-- Prove2me | Definitions.hex_cd.hex_e5.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionComp
-- name    : GroundTheory_GlobalFields_ComplexMultiplication_ReductionComp
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T12:58:23.357629+00:00
-- url     : https://prove2.me/theorems/cde5e381-29f9-5818-b871-d475ce3ec6aa
-- title:
--   Reduction Comp
-- statement:
--   Definitions and structural lemmas for Reduction Comp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionComp.lean

import Mathlib
import Definitions.hex_b0.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionIsogeny
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Global
noncomputable section
open IsLocalRing Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped Polynomial.Bivariate
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
section Generic
variable [W.IsElliptic]
end Generic
section Coordinates
variable {F : Type*} [Field F] [DecidableEq F]
variable {L : Type*} [Field L] [DecidableEq L]
end Coordinates
section Composition
variable (W' W'' : WeierstrassCurve 𝒪) [W'.IsElliptic] [W''.IsElliptic]
end Composition
end
end GroundTheory.Global


