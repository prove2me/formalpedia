-- Prove2me | Definitions.hex_21.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DegenerationCharMapEqOnEvenCharacters
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DegenerationCharMapEqOnEvenCharacters
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T19:05:28.403592+00:00
-- url     : https://prove2.me/theorems/21147a17-1b47-5c18-9501-2411bc8fd9b2
-- title:
--   Degeneration Char Map Eq On Even Characters
-- statement:
--   Definitions and structural lemmas for Degeneration Char Map Eq On Even Characters, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DegenerationCharMapEqOnEvenCharacters.lean

import Mathlib
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCharacterGroupIso
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_db.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleBaseOfCompleteNormalLocalCharZero
import Definitions.hex_13.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCAndCoordCorrespond
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_28.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSquareGeneratorThroughSquareIsoStatement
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
open MonoidalCategory CartesianMonoidalCategory MonObj
namespace GlobalTheory.SqCompare
end GlobalTheory.SqCompare


