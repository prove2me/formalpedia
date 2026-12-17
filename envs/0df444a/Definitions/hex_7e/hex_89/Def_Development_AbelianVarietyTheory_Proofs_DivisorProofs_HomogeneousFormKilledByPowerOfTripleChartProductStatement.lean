-- Prove2me | Definitions.hex_7e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousFormKilledByPowerOfTripleChartProductStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousFormKilledByPowerOfTripleChartProductStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T02:30:11.729734+00:00
-- url     : https://prove2.me/theorems/7e89c1d2-fb7c-5c85-8749-bf4d9b4b6c80
-- title:
--   Homogeneous Form Killed By Power Of Triple Chart Product Statement
-- statement:
--   Definitions and structural lemmas for Homogeneous Form Killed By Power Of Triple Chart Product Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomogeneousFormKilledByPowerOfTripleChartProductStatement.lean

import Mathlib
import Definitions.hex_96.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousFormKilledByPowerOfTripleChartProduct
import Definitions.hex_a7.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseIdealIdeal
import Definitions.hex_1e.hex_38.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ProjectiveNotIsUnit
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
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


