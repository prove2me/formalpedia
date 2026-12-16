-- Prove2me | Definitions.hex_8c.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnifPolarizationSquareIso
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnifPolarizationSquareIso
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:40:23.908852+00:00
-- url     : https://prove2.me/theorems/8c11eb9a-7843-5c80-9d5e-95d6dc453fa3
-- title:
--   Unif Polarization Square Iso
-- statement:
--   Definitions and structural lemmas for Unif Polarization Square Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnifPolarizationSquareIso.lean

import Mathlib
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCharacterGroupIso
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_db.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleBaseOfCompleteNormalLocalCharZero
import Definitions.hex_ca.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PsiCoordinateTwoNsmulAssociatedPowFourStatement
import Definitions.hex_c8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarisedAbelianPartIsoOfBundleSquareIsoStatement
import Definitions.hex_d5.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DegenerationCharMapEqOnEvenCharactersStatement
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PsiCoordinatesEvenCharactersFourthPowersAssociatStatement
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
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.SqUnifCoord
end GlobalTheory.SqUnifCoord


