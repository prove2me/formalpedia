-- Prove2me | Definitions.hex_ea.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieConditionDescendsFiniteEtaleGaloisCoverStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieConditionDescendsFiniteEtaleGaloisCoverStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:16:43.440972+00:00
-- url     : https://prove2.me/theorems/ea86e67a-b543-5360-be81-006e324675f4
-- title:
--   Lie Condition Descends Finite Etale Galois Cover Statement
-- statement:
--   Definitions and structural lemmas for Lie Condition Descends Finite Etale Galois Cover Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieConditionDescendsFiniteEtaleGaloisCoverStatement.lean

import Mathlib
import Definitions.hex_c8.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieConditionDescendsFiniteEtaleGaloisCover
import Mathlib
import Definitions.hex_4b.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRepFam
import Definitions.hex_b3.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisCoverQuotientFreeFiniteAction
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsQProjOverTargetGaloisCoverNoetherian
import Definitions.hex_40.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsQProjOverOfRelAmpleOverQprojNoetherian
import Definitions.hex_b2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescendsGaloisCoverNoetherianBase
import Definitions.hex_53.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullClsDiag
import Definitions.hex_a8.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSquareBundleDescentGaloisCover
import Definitions.hex_b8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GaloisCoverDescentAndCartesianSquares
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT


