-- Prove2me | Definitions.hex_f3.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasisChangeAdicTensorIdentity
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasisChangeAdicTensorIdentity
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:08:38.599195+00:00
-- url     : https://prove2.me/theorems/f31c1a16-2ca8-512b-a795-cc063074f88e
-- title:
--   Basis Change Adic Tensor Identity
-- statement:
--   Definitions and structural lemmas for Basis Change Adic Tensor Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BasisChangeAdicTensorIdentity.lean

import Mathlib
import Definitions.hex_10.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformizerPowerIntegralRatios
import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount IsDedekindDomain GlobalTheory.AdicSpan
open scoped TensorProduct Classical


