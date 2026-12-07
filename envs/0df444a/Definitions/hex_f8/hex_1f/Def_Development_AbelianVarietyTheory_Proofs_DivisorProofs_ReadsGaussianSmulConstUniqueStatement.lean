-- Prove2me | Definitions.hex_f8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadsGaussianSmulConstUniqueStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadsGaussianSmulConstUniqueStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T13:34:21.291176+00:00
-- url     : https://prove2.me/theorems/f81fdd7f-9dd0-5a71-9744-43718d49fb53
-- title:
--   Reads Gaussian Smul Const Unique Statement
-- statement:
--   Definitions and structural lemmas for Reads Gaussian Smul Const Unique Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReadsGaussianSmulConstUniqueStatement.lean

import Mathlib
import Definitions.hex_08.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadsGaussianSmulConstUnique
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


