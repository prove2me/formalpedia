-- Prove2me | Definitions.hex_40.hex_b6.Def_Development_AutomorphicArithmetic_DivisorFrames_FourierInjectiveSchwartzBruhat
-- name    : Development_AutomorphicArithmetic_DivisorFrames_FourierInjectiveSchwartzBruhat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T16:38:04.215753+00:00
-- url     : https://prove2.me/theorems/40b6b09f-0296-5cf8-a945-e78c3ab30f68
-- title:
--   Fourier Injective Schwartz Bruhat
-- statement:
--   Definitions and structural lemmas for Fourier Injective Schwartz Bruhat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FourierInjectiveSchwartzBruhat.lean

import Mathlib
import Definitions.hex_1f.hex_0b.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBumpB
import Definitions.hex_ea.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceCharacterAnnihilatorCompact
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
open GlobalTheory.ConeBumpB
open scoped GlobalTheory.VacAny


