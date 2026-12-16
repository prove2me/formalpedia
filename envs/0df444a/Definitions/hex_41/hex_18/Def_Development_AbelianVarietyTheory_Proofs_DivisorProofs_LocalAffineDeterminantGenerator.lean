-- Prove2me | Definitions.hex_41.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalAffineDeterminantGenerator
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalAffineDeterminantGenerator
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:46:53.281636+00:00
-- url     : https://prove2.me/theorems/4118643b-255b-5ea4-b240-79190a9d8aa1
-- title:
--   Local Affine Determinant Generator
-- statement:
--   Definitions and structural lemmas for Local Affine Determinant Generator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalAffineDeterminantGenerator.lean

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_40.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitObj
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.RealMult.Obj
end GlobalTheory.RealMult.Obj


