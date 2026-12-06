-- Prove2me | Definitions.hex_45.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CtfRatNormaliser
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CtfRatNormaliser
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:14:07.971731+00:00
-- url     : https://prove2.me/theorems/450714df-33e5-5f10-bf5e-e4916e9d764f
-- title:
--   Ctf Rat Normaliser
-- statement:
--   Definitions and structural lemmas for Ctf Rat Normaliser, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CtfRatNormaliser.lean

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_bc.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegralStatement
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
noncomputable section
namespace GlobalTheory.CtTyp
end GlobalTheory.CtTyp


