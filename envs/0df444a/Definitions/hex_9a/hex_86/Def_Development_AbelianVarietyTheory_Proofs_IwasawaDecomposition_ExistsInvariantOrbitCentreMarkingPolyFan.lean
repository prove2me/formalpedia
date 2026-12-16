-- Prove2me | Definitions.hex_9a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantOrbitCentreMarkingPolyFan
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantOrbitCentreMarkingPolyFan
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:10:02.96257+00:00
-- url     : https://prove2.me/theorems/9a868d85-db6e-536f-b03d-e88267d2b0a1
-- title:
--   Exists Invariant Orbit Centre Marking Poly Fan
-- statement:
--   Definitions and structural lemmas for Exists Invariant Orbit Centre Marking Poly Fan, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsInvariantOrbitCentreMarkingPolyFan.lean

import Mathlib
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_04.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimitiveBalancedFormFracCoordsOfCellMultStatement
import Definitions.hex_db.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarriesExistsMarkedFormInConeStatement
import Definitions.hex_1c.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkedOrbitFormPrimitiveStatement
import Definitions.hex_78.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfMarkedFormsInSameCellSimplicialFanStatement
import Definitions.hex_9e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkedFormCoordinateLtOneInPrimitiveCellStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
namespace GlobalTheory.PolFan.OrbMark
end GlobalTheory.PolFan.OrbMark


