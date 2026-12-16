-- Prove2me | Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PsiCoordinatesEvenCharactersFourthPowersAssociatStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PsiCoordinatesEvenCharactersFourthPowersAssociatStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:04:47.349407+00:00
-- url     : https://prove2.me/theorems/f77b54a4-ac56-5caa-9a54-20ba153c6fa1
-- title:
--   Psi Coordinates Even Characters Fourth Powers Associat Statement
-- statement:
--   Definitions and structural lemmas for Psi Coordinates Even Characters Fourth Powers Associat Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PsiCoordinatesEvenCharactersFourthPowersAssociatStatement.lean

import Mathlib
import Definitions.hex_55.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PsiCoordinatesEvenCharactersFourthPowersAssociat
import Mathlib
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCharacterGroupIso
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_db.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleBaseOfCompleteNormalLocalCharZero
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


