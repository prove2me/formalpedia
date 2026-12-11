-- Prove2me | Definitions.hex_34.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsChartOfTwistedMap
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsChartOfTwistedMap
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-11T06:07:30.11892+00:00
-- url     : https://prove2.me/theorems/3438c70c-731d-55b4-9ed5-3676235363b6
-- title:
--   Exists Chart Of Twisted Map
-- statement:
--   Definitions and structural lemmas for Exists Chart Of Twisted Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsChartOfTwistedMap.lean

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_5a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineDomainNbhdNormalStatement
import Definitions.hex_e9.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SectionsPullPreserveBasicOpensStatement
import Definitions.hex_22.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedMapSendsChartOpensStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
namespace GlobalTheory.ChartPull
end GlobalTheory.ChartPull


