-- Prove2me | Definitions.hex_31.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsEntireUnitAppellHumbertFrameRatio
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsEntireUnitAppellHumbertFrameRatio
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:19:38.315055+00:00
-- url     : https://prove2.me/theorems/310a2947-bc38-53a9-9e31-c7c404eb1e8d
-- title:
--   Exists Entire Unit Appell Humbert Frame Ratio
-- statement:
--   Definitions and structural lemmas for Exists Entire Unit Appell Humbert Frame Ratio, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsEntireUnitAppellHumbertFrameRatio.lean

import Mathlib
import Definitions.hex_d3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TopLeWchartNsmul
import Definitions.hex_30.hex_73.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HermFormPullEqOfLbIsoPow
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames CategoryTheory.MonObj GlobalTheory.AbelianLetters
open scoped LaurentSeries
noncomputable section
namespace GlobalTheory.FrameCompare
open GlobalTheory.PullHermitian
section Val
variable {X Y : Scheme.{0}} (x : Sp ℂ ⟶ X) {L : LB Y} {L' : LB X} (φ : X ⟶ Y)
abbrev ix (j : L.ι) (i : L'.ι) : (LB.div (L.pull φ) L').ι := (fun _ => j, i)
end Val
end GlobalTheory.FrameCompare


