-- Prove2me | Definitions.hex_16.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialArcHolds
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialArcHolds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:44:05.764695+00:00
-- url     : https://prove2.me/theorems/16597885-7a02-5303-9017-329319b1bb41
-- title:
--   Polynomial Arc Holds
-- statement:
--   Definitions and structural lemmas for Polynomial Arc Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolynomialArcHolds.lean

import Mathlib
import Definitions.hex_d8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntOfIsIntegral
import Definitions.hex_a8.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPAdicArcBaseStatement
import Definitions.hex_8c.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcComparisonStatement
import Definitions.hex_22.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcSectionStatement
import Definitions.hex_ac.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcFrameStatement
import Definitions.hex_1e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcValuationStatement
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
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef
namespace GlobalTheory.PolArc
end GlobalTheory.PolArc


