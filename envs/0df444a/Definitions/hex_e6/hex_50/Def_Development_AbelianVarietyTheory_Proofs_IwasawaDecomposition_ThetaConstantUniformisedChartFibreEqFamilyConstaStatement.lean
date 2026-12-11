-- Prove2me | Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaConstantUniformisedChartFibreEqFamilyConstaStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaConstantUniformisedChartFibreEqFamilyConstaStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T21:53:10.603339+00:00
-- url     : https://prove2.me/theorems/e6501430-c9ce-5f44-be8e-77fb3571cc06
-- title:
--   Theta Constant Uniformised Chart Fibre Eq Family Consta Statement
-- statement:
--   Definitions and structural lemmas for Theta Constant Uniformised Chart Fibre Eq Family Consta Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaConstantUniformisedChartFibreEqFamilyConstaStatement.lean

import Mathlib
import Definitions.hex_68.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaConstantUniformisedChartFibreEqFamilyConsta
import Mathlib
import Definitions.hex_b3.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PushInvertibleModelOfIso
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_ee.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KeyAtIffExistsKeyAtVia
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


