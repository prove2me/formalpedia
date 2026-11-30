-- Prove2me | Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:17:20.531751+00:00
-- url     : https://prove2.me/theorems/5dd42bd2-63d0-5125-8411-64057bec01b5
-- title:
--   Has Finite Biproducts Modules
-- statement:
--   Definitions and structural lemmas for Has Finite Biproducts Modules, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/HasFiniteBiproductsModules.lean

import Mathlib
import Definitions.hex_dd.hex_df.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CokernelCoherent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
instance hasFiniteBiproducts_modules (X : Scheme.{u}) : HasFiniteBiproducts X.Modules :=
  .of_hasFiniteProducts
variable {X : Scheme.{u}}
section Biproduct
variable {ι : Type} [Fintype ι] [DecidableEq ι] (M : ι → X.Modules)
end Biproduct
section Image
end Image
end
end GroundTheory.Arith.SchemeCoh


