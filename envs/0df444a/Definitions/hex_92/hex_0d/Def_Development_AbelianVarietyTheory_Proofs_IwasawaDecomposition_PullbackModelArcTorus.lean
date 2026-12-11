-- Prove2me | Definitions.hex_92.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcTorus
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcTorus
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T21:56:12.291932+00:00
-- url     : https://prove2.me/theorems/920ddc63-b84f-5449-b736-e143de1f8784
-- title:
--   Pullback Model Arc Torus
-- statement:
--   Definitions and structural lemmas for Pullback Model Arc Torus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PullbackModelArcTorus.lean

import Mathlib
import Definitions.hex_d8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntOfIsIntegral
import Definitions.hex_e8.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericSectionExtendsNormalStatement
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_18.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsIntegrallyClosedPowerSeries
import Definitions.hex_ad.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcPeriodStatement
import Definitions.hex_3c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcLimitStatement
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
namespace GlobalTheory.PolArcExtend
end GlobalTheory.PolArcExtend


