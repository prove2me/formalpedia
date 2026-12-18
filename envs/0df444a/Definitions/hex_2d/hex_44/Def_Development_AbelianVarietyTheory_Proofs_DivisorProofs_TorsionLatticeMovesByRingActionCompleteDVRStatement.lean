-- Prove2me | Definitions.hex_2d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionLatticeMovesByRingActionCompleteDVRStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionLatticeMovesByRingActionCompleteDVRStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:22:06.741054+00:00
-- url     : https://prove2.me/theorems/2d443a1d-83aa-5257-b567-b04e43a59bee
-- title:
--   Torsion Lattice Moves By Ring Action Complete DVRStatement
-- statement:
--   Definitions and structural lemmas for Torsion Lattice Moves By Ring Action Complete DVRStatement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionLatticeMovesByRingActionCompleteDVRStatement.lean

import Mathlib
import Definitions.hex_0e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionLatticeMovesByRingActionCompleteDVR
import Mathlib
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory


