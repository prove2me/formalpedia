-- Prove2me | Definitions.hex_4b.hex_0a.Def_Development_AutomorphicArithmetic_DivisorFrames_HasWeightAtOfNeZeroIntertwining
-- name    : Development_AutomorphicArithmetic_DivisorFrames_HasWeightAtOfNeZeroIntertwining
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:23:31.390477+00:00
-- url     : https://prove2.me/theorems/4b0aadf0-6dda-54d9-83de-24b34ae1acf1
-- title:
--   Has Weight At Of Ne Zero Intertwining
-- statement:
--   Definitions and structural lemmas for Has Weight At Of Ne Zero Intertwining, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/HasWeightAtOfNeZeroIntertwining.lean

import Mathlib
import Definitions.hex_72.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NontrivialOfNeBot
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightEqOfFinitePartNeBot
import Definitions.hex_ac.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU


