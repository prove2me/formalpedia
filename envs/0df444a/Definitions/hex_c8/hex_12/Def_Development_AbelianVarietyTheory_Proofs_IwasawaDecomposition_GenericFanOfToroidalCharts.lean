-- Prove2me | Definitions.hex_c8.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericFanOfToroidalCharts
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericFanOfToroidalCharts
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:53:53.350576+00:00
-- url     : https://prove2.me/theorems/c8121358-b4b1-58cf-a2c1-f87d5ebe23a9
-- title:
--   Generic Fan Of Toroidal Charts
-- statement:
--   Definitions and structural lemmas for Generic Fan Of Toroidal Charts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GenericFanOfToroidalCharts.lean

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_b6.hex_71.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ToroidalChartsForFan_6a43ab9cb065e27d
import Definitions.hex_c2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasConesIff
import Definitions.hex_9b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeAtOfToricChartStatement
import Definitions.hex_f3.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeAtInteriorPointStatement
import Definitions.hex_2c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToricChartsGlobalConditionsStatement
import Definitions.hex_81.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToricChartsPolarizedModelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
namespace GlobalTheory.GenFan
end GlobalTheory.GenFan


