-- Prove2me | Definitions.hex_7a.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetBigCellCoordinateJacobianVerticalChangesEqOneStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetBigCellCoordinateJacobianVerticalChangesEqOneStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T16:29:49.930944+00:00
-- url     : https://prove2.me/theorems/7a39259c-f090-5a9d-aaad-7ffb3f6fee45
-- title:
--   Det Big Cell Coordinate Jacobian Vertical Changes Eq One Statement
-- statement:
--   Definitions and structural lemmas for Det Big Cell Coordinate Jacobian Vertical Changes Eq One Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetBigCellCoordinateJacobianVerticalChangesEqOneStatement.lean

import Mathlib
import Definitions.hex_83.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetBigCellCoordinateJacobianVerticalChangesEqOne
import Definitions.hex_09.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBaseFrame
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
open GlobalTheory.FlagMod (ev frX frVec)
open GlobalTheory.FlagTan (psiSet HIx VIx TIx IsDef IsVert KSIso)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (tv)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.LogPole
open scoped Classical


