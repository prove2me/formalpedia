-- Prove2me | Definitions.hex_1f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSupportCompactInvarianceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSupportCompactInvarianceStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T21:08:26.794113+00:00
-- url     : https://prove2.me/theorems/1f71c8fb-1a3b-510e-916d-17b37624e890
-- title:
--   Adelic Schwartz Support Compact Invariance Statement
-- statement:
--   Definitions and structural lemmas for Adelic Schwartz Support Compact Invariance Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicSchwartzSupportCompactInvarianceStatement.lean

import Mathlib
import Definitions.hex_ec.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSupportCompactInvariance
import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open Matrix


