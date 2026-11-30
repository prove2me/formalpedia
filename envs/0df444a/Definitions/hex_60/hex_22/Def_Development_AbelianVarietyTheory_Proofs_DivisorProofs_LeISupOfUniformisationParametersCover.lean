-- Prove2me | Definitions.hex_60.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeISupOfUniformisationParametersCover
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeISupOfUniformisationParametersCover
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T15:23:47.934335+00:00
-- url     : https://prove2.me/theorems/602263d8-d2a7-5472-887a-c7f656497cd6
-- title:
--   Le ISup Of Uniformisation Parameters Cover
-- statement:
--   Definitions and structural lemmas for Le ISup Of Uniformisation Parameters Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeISupOfUniformisationParametersCover.lean

import Mathlib
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_a1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPreimageValueRulesStatement
import Definitions.hex_35.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalIdealAffineOpenEqVanishingUniformisationPStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CechPer
end GlobalTheory.CechPer


