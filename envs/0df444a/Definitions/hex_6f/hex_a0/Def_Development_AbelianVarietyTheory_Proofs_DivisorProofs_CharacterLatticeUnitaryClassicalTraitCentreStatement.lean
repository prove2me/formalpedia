-- Prove2me | Definitions.hex_6f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterLatticeUnitaryClassicalTraitCentreStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterLatticeUnitaryClassicalTraitCentreStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:56:23.409665+00:00
-- url     : https://prove2.me/theorems/6fa02a82-f68f-5b22-878d-de8a95e20136
-- title:
--   Character Lattice Unitary Classical Trait Centre Statement
-- statement:
--   Definitions and structural lemmas for Character Lattice Unitary Classical Trait Centre Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterLatticeUnitaryClassicalTraitCentreStatement.lean

import Mathlib
import Definitions.hex_45.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterLatticeUnitaryClassicalTraitCentre
import Mathlib
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsExt
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.FibLat
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory
open Classical


