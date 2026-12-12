-- Prove2me | Definitions.hex_4f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDvrLiftThroughEtaleChart
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDvrLiftThroughEtaleChart
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:36:30.8097+00:00
-- url     : https://prove2.me/theorems/4f1db0d2-9224-5951-9b4c-3d514c6b2d8d
-- title:
--   Exists Dvr Lift Through Etale Chart
-- statement:
--   Definitions and structural lemmas for Exists Dvr Lift Through Etale Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDvrLiftThroughEtaleChart.lean

import Mathlib
import Definitions.hex_c2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasConesIff
import Definitions.hex_cb.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialSupportHolds
import Definitions.hex_ab.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferModels
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_05.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDvrResidueExtensionStatement
import Definitions.hex_a0.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimitiveElementCompleteStatement
import Definitions.hex_bb.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHenselRootResidueStatement
import Definitions.hex_42.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialApproxPowMaximalStatement
import Definitions.hex_9f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialApproxUniquenessStatement
import Definitions.hex_22.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HenselRootsCompatibleStatement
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
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
namespace GlobalTheory.ChartLift
end GlobalTheory.ChartLift


