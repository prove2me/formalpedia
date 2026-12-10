-- Prove2me | Definitions.hex_3e.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerTangentDifference
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerTangentDifference
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T12:42:00.802483+00:00
-- url     : https://prove2.me/theorems/3e5c72da-3032-5e0b-b699-55a6e05a1f95
-- title:
--   Kodaira Spencer Tangent Difference
-- statement:
--   Definitions and structural lemmas for Kodaira Spencer Tangent Difference, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KodairaSpencerTangentDifference.lean

import Mathlib
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_02.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversalFirstOrderDeformationStatement
import Definitions.hex_1d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerMatrixUniqueStatement
import Definitions.hex_48.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecLocalHomFactorsAffineOpenStatement
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareZeroDeformationFactorsThroughLinearStatement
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
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory
namespace GlobalTheory.FlagTan
end GlobalTheory.FlagTan


