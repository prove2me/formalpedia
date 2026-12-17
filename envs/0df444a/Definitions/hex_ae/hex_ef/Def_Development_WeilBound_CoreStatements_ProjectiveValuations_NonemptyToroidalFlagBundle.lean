-- Prove2me | Definitions.hex_ae.hex_ef.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_NonemptyToroidalFlagBundle
-- name    : Development_WeilBound_CoreStatements_ProjectiveValuations_NonemptyToroidalFlagBundle
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:57:00.669482+00:00
-- url     : https://prove2.me/theorems/aeef1556-7f84-5c7f-aed8-de29c997d197
-- title:
--   Nonempty Toroidal Flag Bundle
-- statement:
--   Definitions and structural lemmas for Nonempty Toroidal Flag Bundle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ProjectiveValuations/NonemptyToroidalFlagBundle.lean

import Mathlib
import Definitions.hex_30.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CuspOnto
import Definitions.hex_31.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsValuationSubringComplexPrimeMemNonunits
import Definitions.hex_46.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLevelGoodAtAllPrimesAndIdx
import Definitions.hex_c6.hex_ed.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsVanBdOfMemExtVanZ
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_48.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFlagNonempty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj


