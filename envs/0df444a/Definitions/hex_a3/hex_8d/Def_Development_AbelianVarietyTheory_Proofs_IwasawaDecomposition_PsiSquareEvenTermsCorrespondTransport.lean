-- Prove2me | Definitions.hex_a3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PsiSquareEvenTermsCorrespondTransport
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PsiSquareEvenTermsCorrespondTransport
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:49:45.912799+00:00
-- url     : https://prove2.me/theorems/a38da774-868c-54a4-90ab-b7c58c7e60b5
-- title:
--   Psi Square Even Terms Correspond Transport
-- statement:
--   Definitions and structural lemmas for Psi Square Even Terms Correspond Transport, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PsiSquareEvenTermsCorrespondTransport.lean

import Mathlib
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCharacterGroupIso
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_db.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleBaseOfCompleteNormalLocalCharZero
import Definitions.hex_c0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTrivialisationsCorrespond
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_ef.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBundleSquareSectionTransportExpansionStatement
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TermExpansionWeightCorrespondenceAtLevelStatement
import Definitions.hex_4a.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorusCoordSquaresCorrespondStatement
import Definitions.hex_9a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbelianPartSectionSqEqOfThickeningPointsStatement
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
noncomputable section
namespace GlobalTheory.SqCorr
end GlobalTheory.SqCorr


