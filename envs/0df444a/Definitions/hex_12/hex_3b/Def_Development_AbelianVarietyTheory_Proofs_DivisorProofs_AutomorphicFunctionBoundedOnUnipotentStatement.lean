-- Prove2me | Definitions.hex_12.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFunctionBoundedOnUnipotentStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFunctionBoundedOnUnipotentStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T15:05:20.073698+00:00
-- url     : https://prove2.me/theorems/123b3507-1823-56c7-97c0-dbd43d19587e
-- title:
--   Automorphic Function Bounded On Unipotent Statement
-- statement:
--   Definitions and structural lemmas for Automorphic Function Bounded On Unipotent Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicFunctionBoundedOnUnipotentStatement.lean

import Mathlib
import Definitions.hex_f8.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFunctionBoundedOnUnipotent
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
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


