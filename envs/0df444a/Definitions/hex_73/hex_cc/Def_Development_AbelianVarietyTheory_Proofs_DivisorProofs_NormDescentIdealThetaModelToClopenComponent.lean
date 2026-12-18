-- Prove2me | Definitions.hex_73.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormDescentIdealThetaModelToClopenComponent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormDescentIdealThetaModelToClopenComponent
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T00:14:49.586893+00:00
-- url     : https://prove2.me/theorems/73ccf693-9cb2-5de1-8084-32c6c0630845
-- title:
--   Norm Descent Ideal Theta Model To Clopen Component
-- statement:
--   Definitions and structural lemmas for Norm Descent Ideal Theta Model To Clopen Component, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormDescentIdealThetaModelToClopenComponent.lean

import Mathlib
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_03.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonUnitAt
import Definitions.hex_ab.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferModels
import Definitions.hex_72.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitExistsAfterFiniteExtensionOfCompleteDVRStatement
import Definitions.hex_58.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormDescentIdealSheafFiniteOpenClosedImageStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
namespace GlobalTheory.NormDown
end GlobalTheory.NormDown


