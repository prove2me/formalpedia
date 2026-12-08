-- Prove2me | Definitions.hex_3b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformAdelicSchwartzHasFiniteLevelCMStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformAdelicSchwartzHasFiniteLevelCMStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-08T06:54:31.216696+00:00
-- url     : https://prove2.me/theorems/3bde2b00-6fb5-5dc8-b257-64eac06d8db5
-- title:
--   Theta Transform Adelic Schwartz Has Finite Level CMStatement
-- statement:
--   Definitions and structural lemmas for Theta Transform Adelic Schwartz Has Finite Level CMStatement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTransformAdelicSchwartzHasFiniteLevelCMStatement.lean

import Mathlib
import Definitions.hex_02.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformAdelicSchwartzHasFiniteLevelCM
import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_bb.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRatPairIff
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLintegralSqEqMulSetLIntegralThetaTransformStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF


