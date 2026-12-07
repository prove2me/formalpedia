-- Prove2me | Definitions.hex_57.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStandardPositiveDefiniteHermitianSpaceRankStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStandardPositiveDefiniteHermitianSpaceRankStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:56:37.190484+00:00
-- url     : https://prove2.me/theorems/57cb9c34-d507-5829-89bf-db27f6927a30
-- title:
--   Exists Standard Positive Definite Hermitian Space Rank Statement
-- statement:
--   Definitions and structural lemmas for Exists Standard Positive Definite Hermitian Space Rank Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStandardPositiveDefiniteHermitianSpaceRankStatement.lean

import Mathlib
import Definitions.hex_ff.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStandardPositiveDefiniteHermitianSpaceRank
import Mathlib
import Definitions.hex_1e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPeriodSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 Hf lamOf area Th U)
open Formalism.MainNotions.StandardLatticesGL3 (WeilO HeckeU TT stdL pt oddE0)
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict GlobalTheory.NormExact
open GlobalTheory.BotFormula (IsFinPt)
open GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral (IsDefiniteSpace IsOpenCompactLevel)
attribute [local instance] Formalism.BasicNotions.Host.cmStar


