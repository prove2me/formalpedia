-- Prove2me | Definitions.hex_c0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupExistsHolds
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupExistsHolds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T02:28:38.574482+00:00
-- url     : https://prove2.me/theorems/c0d4c5ba-6a36-5c94-b03b-96eb12d5a9c9
-- title:
--   Blowup Exists Holds
-- statement:
--   Definitions and structural lemmas for Blowup Exists Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlowupExistsHolds.lean

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_e0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OpenImmersionCompStructureEqGeneric
import Definitions.hex_a7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionOfIsIsoRestrict
import Definitions.hex_ac.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryIdealPowerMapsStatement
import Definitions.hex_8b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericPreimageEqRangeStatement
import Definitions.hex_5d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseImageBoundaryPowerStatement
import Definitions.hex_ef.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCartierOnNormalizedBlowupStatement
import Definitions.hex_20.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormalizedBlowupPolarizationStatement
import Definitions.hex_ec.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AmpleTwistBlowupEventuallyStatement
import Definitions.hex_ef.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteNormalizationIsoStatement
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
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan
namespace GlobalTheory.TorRef
end GlobalTheory.TorRef


