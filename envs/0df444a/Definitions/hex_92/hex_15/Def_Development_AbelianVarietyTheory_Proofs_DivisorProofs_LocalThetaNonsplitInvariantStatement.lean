-- Prove2me | Definitions.hex_92.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalThetaNonsplitInvariantStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalThetaNonsplitInvariantStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T12:51:26.995483+00:00
-- url     : https://prove2.me/theorems/921528ca-1d85-56be-8461-7759dc7f8928
-- title:
--   Local Theta Nonsplit Invariant Statement
-- statement:
--   Definitions and structural lemmas for Local Theta Nonsplit Invariant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalThetaNonsplitInvariantStatement.lean

import Mathlib
import Definitions.hex_0e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalThetaNonsplitInvariant
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine


