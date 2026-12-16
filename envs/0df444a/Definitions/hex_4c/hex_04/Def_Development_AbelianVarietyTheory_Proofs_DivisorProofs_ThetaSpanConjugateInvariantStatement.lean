-- Prove2me | Definitions.hex_4c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSpanConjugateInvariantStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSpanConjugateInvariantStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T12:43:50.557567+00:00
-- url     : https://prove2.me/theorems/4c042173-a5b4-52f3-ae64-8db0d709e3b3
-- title:
--   Theta Span Conjugate Invariant Statement
-- statement:
--   Definitions and structural lemmas for Theta Span Conjugate Invariant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSpanConjugateInvariantStatement.lean

import Mathlib
import Definitions.hex_39.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSpanConjugateInvariant
import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_96.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
open GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability


