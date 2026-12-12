-- Prove2me | Definitions.hex_62.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreconnectedInUnionAnalytic
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreconnectedInUnionAnalytic
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:42:38.4611+00:00
-- url     : https://prove2.me/theorems/62956c38-86ed-5d49-8dda-21c3fb42e485
-- title:
--   Preconnected In Union Analytic
-- statement:
--   Definitions and structural lemmas for Preconnected In Union Analytic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PreconnectedInUnionAnalytic.lean

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_57.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompReixMemAdm
import Definitions.hex_72.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalInvariantFormUnique
import Definitions.hex_36.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDiagonalCoordsEqPosMulAdeleHaar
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.DblBox


