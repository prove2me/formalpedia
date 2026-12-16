-- Prove2me | Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalAffineDeterminantGeneratorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalAffineDeterminantGeneratorStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:24:16.464254+00:00
-- url     : https://prove2.me/theorems/d474a30f-4384-557b-b348-8804f01cc921
-- title:
--   Local Affine Determinant Generator Statement
-- statement:
--   Definitions and structural lemmas for Local Affine Determinant Generator Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalAffineDeterminantGeneratorStatement.lean

import Mathlib
import Definitions.hex_41.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalAffineDeterminantGenerator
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


