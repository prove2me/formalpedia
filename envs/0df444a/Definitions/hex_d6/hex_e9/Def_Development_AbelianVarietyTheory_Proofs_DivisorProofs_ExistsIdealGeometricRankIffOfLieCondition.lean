-- Prove2me | Definitions.hex_d6.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealGeometricRankIffOfLieCondition
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealGeometricRankIffOfLieCondition
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T23:37:14.109069+00:00
-- url     : https://prove2.me/theorems/d6e98204-b24f-5fa7-9dba-4c9ccf682dae
-- title:
--   Exists Ideal Geometric Rank Iff Of Lie Condition
-- statement:
--   Definitions and structural lemmas for Exists Ideal Geometric Rank Iff Of Lie Condition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdealGeometricRankIffOfLieCondition.lean

import Mathlib
import Definitions.hex_9e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatActApply
import Definitions.hex_5e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitTwoMulRhoSubTr
import Definitions.hex_9a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMulEigenPartProjectionMatrixEqScalarStatement
import Definitions.hex_ae.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenPartProjectionMatrixMapMulVecOfEigenvectorStatement
import Definitions.hex_b1.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRangeMapIdempotentEqRankAtStalkStatement
import Definitions.hex_b4.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRankIdealOfIdempotentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UPel.HT.LieLin.RankIdeal
open Matrix
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieLin
end GlobalTheory.UPel.HT.LieLin.RankIdeal


