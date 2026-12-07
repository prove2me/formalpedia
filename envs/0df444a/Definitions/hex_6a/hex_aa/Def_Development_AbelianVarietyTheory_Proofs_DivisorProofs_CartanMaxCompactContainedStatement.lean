-- Prove2me | Definitions.hex_6a.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanMaxCompactContainedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanMaxCompactContainedStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T13:38:46.188877+00:00
-- url     : https://prove2.me/theorems/6aaa5967-f590-5f2a-b3ff-7128cc037e5d
-- title:
--   Cartan Max Compact Contained Statement
-- statement:
--   Definitions and structural lemmas for Cartan Max Compact Contained Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartanMaxCompactContainedStatement.lean

import Mathlib
import Definitions.hex_0c.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanMaxCompactContained
import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_96.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_c3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevSplitOf
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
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


