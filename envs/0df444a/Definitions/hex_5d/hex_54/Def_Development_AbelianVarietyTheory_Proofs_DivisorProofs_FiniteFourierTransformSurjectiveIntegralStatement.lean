-- Prove2me | Definitions.hex_5d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFourierTransformSurjectiveIntegralStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFourierTransformSurjectiveIntegralStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T03:12:31.713551+00:00
-- url     : https://prove2.me/theorems/5d54256d-89ef-5a4f-ae99-dc2cc4c6f466
-- title:
--   Finite Fourier Transform Surjective Integral Statement
-- statement:
--   Definitions and structural lemmas for Finite Fourier Transform Surjective Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFourierTransformSurjectiveIntegralStatement.lean

import Mathlib
import Definitions.hex_1a.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFourierTransformSurjectiveIntegral
import Mathlib
import Definitions.hex_72.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualFor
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeylFour
open scoped GlobalTheory.VacAny


