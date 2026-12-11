-- Prove2me | Definitions.hex_d7.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PsiCoordinateTwoNsmulAssociatedPowFour
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PsiCoordinateTwoNsmulAssociatedPowFour
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:29:18.957618+00:00
-- url     : https://prove2.me/theorems/d75b0997-2ea9-525c-8cc2-564075ebaa24
-- title:
--   Psi Coordinate Two Nsmul Associated Pow Four
-- statement:
--   Definitions and structural lemmas for Psi Coordinate Two Nsmul Associated Pow Four, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PsiCoordinateTwoNsmulAssociatedPowFour.lean

import Mathlib
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCharacterGroupIso
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_db.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleBaseOfCompleteNormalLocalCharZero
import Definitions.hex_77.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PsiCoordinateEqUnitMulTauCoordinate
import Definitions.hex_13.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGoodIntegral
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
namespace GlobalTheory.PsiDoubleCoord
open GlobalTheory.PeriodBalance GlobalTheory.PsiTauCoordRel MonoidalCategory CartesianMonoidalCategory MonObj GrpObj
section
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
end
end GlobalTheory.PsiDoubleCoord


