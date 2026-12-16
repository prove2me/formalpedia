-- Prove2me | Definitions.hex_82.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSiegelDomainDecayStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSiegelDomainDecayStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:47:41.223789+00:00
-- url     : https://prove2.me/theorems/82b69d11-1090-5880-b823-ee51c55a390e
-- title:
--   Schwartz Siegel Domain Decay Statement
-- statement:
--   Definitions and structural lemmas for Schwartz Siegel Domain Decay Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzSiegelDomainDecayStatement.lean

import Mathlib
import Definitions.hex_f5.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSiegelDomainDecay
import Definitions.hex_17.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorusUOne
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay


