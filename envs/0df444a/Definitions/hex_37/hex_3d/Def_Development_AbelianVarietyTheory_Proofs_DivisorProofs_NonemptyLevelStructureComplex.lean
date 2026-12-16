-- Prove2me | Definitions.hex_37.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyLevelStructureComplex
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyLevelStructureComplex
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:36:32.470169+00:00
-- url     : https://prove2.me/theorems/373d5407-c7e4-5f1a-9ce0-b8baae057924
-- title:
--   Nonempty Level Structure Complex
-- statement:
--   Definitions and structural lemmas for Nonempty Level Structure Complex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyLevelStructureComplex.lean

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_3f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolarisedAVIsoDescendsOfRationalThreeTorsion
import Definitions.hex_4b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealMultiplicationUniformizationStatement
import Definitions.hex_5d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionBasisRealMultiplicationStatement
import Definitions.hex_bc.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointDefinedOverBaseStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.RealMult.Obj
end GlobalTheory.RealMult.Obj


