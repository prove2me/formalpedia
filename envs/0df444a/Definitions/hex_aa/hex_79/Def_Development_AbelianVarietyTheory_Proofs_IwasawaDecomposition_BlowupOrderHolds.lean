-- Prove2me | Definitions.hex_aa.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupOrderHolds
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupOrderHolds
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T00:34:26.754067+00:00
-- url     : https://prove2.me/theorems/aa79307e-cbed-5030-bd55-599d59d1b25a
-- title:
--   Blowup Order Holds
-- statement:
--   Definitions and structural lemmas for Blowup Order Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlowupOrderHolds.lean

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_78.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorArcBlowupStatement
import Definitions.hex_a3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBlowupCombinedStatement
import Definitions.hex_2c.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeConditionsProductStatement
import Definitions.hex_3d.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConesOfPhiDivisorStatement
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
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan
namespace GlobalTheory.TorRef
end GlobalTheory.TorRef


