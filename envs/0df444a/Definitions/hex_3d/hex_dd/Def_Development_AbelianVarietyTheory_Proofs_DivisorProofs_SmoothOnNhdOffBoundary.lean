-- Prove2me | Definitions.hex_3d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOnNhdOffBoundary
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOnNhdOffBoundary
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:22:50.905113+00:00
-- url     : https://prove2.me/theorems/3ddd00c4-eadb-48de-bbf2-be42b1f61e31
-- title:
--   Smooth On Nhd Off Boundary
-- statement:
--   Definitions and structural lemmas for Smooth On Nhd Off Boundary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothOnNhdOffBoundary.lean

import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
namespace GlobalTheory.PoincSmooth
open scoped ContDiff
end GlobalTheory.PoincSmooth


