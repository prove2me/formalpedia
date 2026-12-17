-- Prove2me | Definitions.hex_8a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemPrimitiveDeRhamCohomologyOfAdditivePeriodsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemPrimitiveDeRhamCohomologyOfAdditivePeriodsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:19:56.792423+00:00
-- url     : https://prove2.me/theorems/8ae11a6c-7dac-5100-ad6d-49bb76900c51
-- title:
--   Mem Primitive De Rham Cohomology Of Additive Periods Statement
-- statement:
--   Definitions and structural lemmas for Mem Primitive De Rham Cohomology Of Additive Periods Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemPrimitiveDeRhamCohomologyOfAdditivePeriodsStatement.lean

import Mathlib
import Definitions.hex_58.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemPrimitiveDeRhamCohomologyOfAdditivePeriods
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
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


