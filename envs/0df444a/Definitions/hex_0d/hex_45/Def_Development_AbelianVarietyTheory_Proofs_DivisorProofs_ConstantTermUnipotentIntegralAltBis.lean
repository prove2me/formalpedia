-- Prove2me | Definitions.hex_0d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegralAltBis
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegralAltBis
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:30:16.688537+00:00
-- url     : https://prove2.me/theorems/0d451457-6063-58f8-ab7a-d2c92156f941
-- title:
--   Constant Term Unipotent Integral Alt Bis
-- statement:
--   Definitions and structural lemmas for Constant Term Unipotent Integral Alt Bis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermUnipotentIntegralAltBis.lean

import Mathlib
import Definitions.hex_45.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CtfRatNormaliser
import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)


