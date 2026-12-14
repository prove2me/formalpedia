-- Prove2me | Definitions.hex_46.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryEndomorphismsTorsionExtendSemiAbelianStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryEndomorphismsTorsionExtendSemiAbelianStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T05:46:19.913131+00:00
-- url     : https://prove2.me/theorems/46c84bc0-959d-5623-bcbf-67aea84dd841
-- title:
--   Unitary Endomorphisms Torsion Extend Semi Abelian Statement
-- statement:
--   Definitions and structural lemmas for Unitary Endomorphisms Torsion Extend Semi Abelian Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryEndomorphismsTorsionExtendSemiAbelianStatement.lean

import Mathlib
import Definitions.hex_93.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryEndomorphismsTorsionExtendSemiAbelian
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


