-- Prove2me | Definitions.hex_d5.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DegenerationCharMapEqOnEvenCharactersStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DegenerationCharMapEqOnEvenCharactersStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:37:51.259474+00:00
-- url     : https://prove2.me/theorems/d55b3d46-9ec6-52b7-bfa0-ad1d94f3cac8
-- title:
--   Degeneration Char Map Eq On Even Characters Statement
-- statement:
--   Definitions and structural lemmas for Degeneration Char Map Eq On Even Characters Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DegenerationCharMapEqOnEvenCharactersStatement.lean

import Mathlib
import Definitions.hex_21.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DegenerationCharMapEqOnEvenCharacters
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


