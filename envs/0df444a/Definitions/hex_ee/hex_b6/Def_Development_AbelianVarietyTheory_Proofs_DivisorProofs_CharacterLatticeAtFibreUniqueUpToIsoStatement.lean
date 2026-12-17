-- Prove2me | Definitions.hex_ee.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterLatticeAtFibreUniqueUpToIsoStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterLatticeAtFibreUniqueUpToIsoStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:49:04.763578+00:00
-- url     : https://prove2.me/theorems/eeb68370-ec3e-51f1-bf96-2f419a8d0c7a
-- title:
--   Character Lattice At Fibre Unique Up To Iso Statement
-- statement:
--   Definitions and structural lemmas for Character Lattice At Fibre Unique Up To Iso Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterLatticeAtFibreUniqueUpToIsoStatement.lean

import Mathlib
import Definitions.hex_9f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterLatticeAtFibreUniqueUpToIso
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


