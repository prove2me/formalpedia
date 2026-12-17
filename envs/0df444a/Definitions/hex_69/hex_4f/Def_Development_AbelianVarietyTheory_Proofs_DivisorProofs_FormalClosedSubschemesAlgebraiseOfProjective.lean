-- Prove2me | Definitions.hex_69.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalClosedSubschemesAlgebraiseOfProjective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalClosedSubschemesAlgebraiseOfProjective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T03:58:31.99164+00:00
-- url     : https://prove2.me/theorems/694fc28d-bd4e-5a1d-b617-bcd646491b48
-- title:
--   Formal Closed Subschemes Algebraise Of Projective
-- statement:
--   Definitions and structural lemmas for Formal Closed Subschemes Algebraise Of Projective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalClosedSubschemesAlgebraiseOfProjective.lean

import Mathlib
import Definitions.hex_a7.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseIdealIdeal
import Definitions.hex_1e.hex_38.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ProjectiveNotIsUnit
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
import Definitions.hex_13.hex_43.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfThickenings
import Definitions.hex_46.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProjectiveAlgebraisationFormalEmbeddingComStatement
import Definitions.hex_04.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReductionClosedSubschemeIffIdealEqStatement
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatibleReductionSystemGivesThickeningTowerStatement
import Definitions.hex_77.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedImmersionOfVeryAmpleSectionsCompatibleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.FormalAlg GlobalTheory.Degen.FormalEmb


