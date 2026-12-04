-- Prove2me | Definitions.hex_ad.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFourierSchwartzStableStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFourierSchwartzStableStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T21:05:37.634483+00:00
-- url     : https://prove2.me/theorems/ad87f5f9-5a59-5953-9827-995fe9eb08ef
-- title:
--   Local Fourier Schwartz Stable Statement
-- statement:
--   Definitions and structural lemmas for Local Fourier Schwartz Stable Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFourierSchwartzStableStatement.lean

import Mathlib
import Definitions.hex_60.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFourierSchwartzStable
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


