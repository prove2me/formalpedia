-- Prove2me | Definitions.hex_59.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedAdaptedFlagPositiveQThird
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedAdaptedFlagPositiveQThird
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T13:29:59.855808+00:00
-- url     : https://prove2.me/theorems/59ae7308-4de3-534f-9026-3d02c84e08f5
-- title:
--   Matched Adapted Flag Positive QThird
-- statement:
--   Definitions and structural lemmas for Matched Adapted Flag Positive QThird, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedAdaptedFlagPositiveQThird.lean

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_96.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_c3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevSplitOf
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_e3.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAutLinTransl
import Definitions.hex_a4.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDualGram
import Definitions.hex_5c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementCartanStatement
import Definitions.hex_f9.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsoPlaneEisensteinStrip
import Definitions.hex_6a.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanMaxCompactContainedStatement
import Definitions.hex_4c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSpanConjugateInvariantStatement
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
namespace GlobalTheory.ThK.DescB.LevAutSup
end GlobalTheory.ThK.DescB.LevAutSup
end


