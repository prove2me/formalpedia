-- Prove2me | Definitions.hex_df.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernCurvatureHermitianFormula
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernCurvatureHermitianFormula
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:29:03.248072+00:00
-- url     : https://prove2.me/theorems/dff315e6-bec5-4ef6-9335-68a7e04393f8
-- title:
--   Chern Curvature Hermitian Formula
-- statement:
--   Definitions and structural lemmas for Chern Curvature Hermitian Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernCurvatureHermitianFormula.lean

import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
open ComplexConjugate
namespace GlobalTheory.CurvConstVec
end GlobalTheory.CurvConstVec


