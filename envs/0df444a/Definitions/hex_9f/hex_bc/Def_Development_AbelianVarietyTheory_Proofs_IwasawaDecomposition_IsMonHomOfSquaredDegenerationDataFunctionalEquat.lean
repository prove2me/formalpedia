-- Prove2me | Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsMonHomOfSquaredDegenerationDataFunctionalEquat
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsMonHomOfSquaredDegenerationDataFunctionalEquat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:54:12.098477+00:00
-- url     : https://prove2.me/theorems/9fbcd07f-823c-52e6-87ea-d72243aa0618
-- title:
--   Is Mon Hom Of Squared Degeneration Data Functional Equat
-- statement:
--   Definitions and structural lemmas for Is Mon Hom Of Squared Degeneration Data Functional Equat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsMonHomOfSquaredDegenerationDataFunctionalEquat.lean

import Mathlib
import Definitions.hex_77.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightTwoFactorSqValuesCorrespondStatement
import Definitions.hex_49.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PsiCoordinatesFourthPowerAssociatedStatement
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCharacterGroupIso
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_db.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleBaseOfCompleteNormalLocalCharZero
import Definitions.hex_c0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTrivialisationsCorrespond
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.ShFam GlobalTheory.Models GlobalTheory.SiegLoc GlobalTheory.LN GlobalTheory
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PsiFourth
end GlobalTheory.PsiFourth


