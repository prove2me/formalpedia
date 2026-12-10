-- Prove2me | Definitions.hex_5d.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NomePowerSeriesDvdOfSumBoundedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NomePowerSeriesDvdOfSumBoundedStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T16:12:08.975639+00:00
-- url     : https://prove2.me/theorems/5d20c3e8-0c2e-53c0-888e-9fbe80779979
-- title:
--   Nome Power Series Dvd Of Sum Bounded Statement
-- statement:
--   Definitions and structural lemmas for Nome Power Series Dvd Of Sum Bounded Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NomePowerSeriesDvdOfSumBoundedStatement.lean

import Mathlib
import Definitions.hex_7d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NomePowerSeriesDvdOfSumBounded
import Mathlib
import Definitions.hex_b3.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PushInvertibleModelOfIso
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_27.hex_3e.Thm_GlobalTheory_FlagMod_le_preimage_comp
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_31.hex_97.Thm_GlobalTheory_UnifDifferential_le_preimage_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open GlobalTheory.FlagMod (GChart ev tau tau_le le_preimage_comp)
open scoped LaurentSeries


