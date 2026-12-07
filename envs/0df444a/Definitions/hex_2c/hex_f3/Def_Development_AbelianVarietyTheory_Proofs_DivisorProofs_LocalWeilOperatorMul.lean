-- Prove2me | Definitions.hex_2c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilOperatorMul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilOperatorMul
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:51:17.618925+00:00
-- url     : https://prove2.me/theorems/2cf3ba93-bc62-5456-ae46-21cdcd5754ed
-- title:
--   Local Weil Operator Mul
-- statement:
--   Definitions and structural lemmas for Local Weil Operator Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalWeilOperatorMul.lean

import Mathlib
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionMapsSchwartz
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
namespace GlobalTheory.ThK.InfB
end GlobalTheory.ThK.InfB


