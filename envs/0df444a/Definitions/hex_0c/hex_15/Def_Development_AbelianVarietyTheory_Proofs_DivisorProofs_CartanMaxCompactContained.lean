-- Prove2me | Definitions.hex_0c.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanMaxCompactContained
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanMaxCompactContained
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T02:36:41.753643+00:00
-- url     : https://prove2.me/theorems/0c1543c6-2617-5949-8061-bce29bd15dae
-- title:
--   Cartan Max Compact Contained
-- statement:
--   Definitions and structural lemmas for Cartan Max Compact Contained, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartanMaxCompactContained.lean

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_96.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_c3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevSplitOf
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_5b.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactOfSkewHermitianTwist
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
noncomputable section
namespace GlobalTheory.ThK.SqIntMaxCptGen
open GlobalTheory.ThK.SqIntMaxCpt
end GlobalTheory.ThK.SqIntMaxCptGen


