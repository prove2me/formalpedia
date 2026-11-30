-- Prove2me | Definitions.hex_9e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsZeroSectionValueInPowerFrame
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsZeroSectionValueInPowerFrame
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:07:29.328855+00:00
-- url     : https://prove2.me/theorems/9e5b117c-84aa-5c5d-90f9-54c53472527b
-- title:
--   Exists Zero Section Value In Power Frame
-- statement:
--   Definitions and structural lemmas for Exists Zero Section Value In Power Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsZeroSectionValueInPowerFrame.lean

import Mathlib
import Definitions.hex_c8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv
noncomputable section
namespace GlobalTheory.HomFixUnivVals
open TopologicalSpace Opposite
end GlobalTheory.HomFixUnivVals


