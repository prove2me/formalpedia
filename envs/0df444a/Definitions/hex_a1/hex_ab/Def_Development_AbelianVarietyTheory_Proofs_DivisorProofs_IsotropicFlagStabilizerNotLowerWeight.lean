-- Prove2me | Definitions.hex_a1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicFlagStabilizerNotLowerWeight
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicFlagStabilizerNotLowerWeight
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T20:38:18.58049+00:00
-- url     : https://prove2.me/theorems/a1ab0110-14d8-5668-b414-344e8b7bfc54
-- title:
--   Isotropic Flag Stabilizer Not Lower Weight
-- statement:
--   Definitions and structural lemmas for Isotropic Flag Stabilizer Not Lower Weight, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicFlagStabilizerNotLowerWeight.lean

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open scoped TensorProduct
open GlobalTheory.Mem.UnipCocompact
open Formalism.UG (cT cT_mul cT_one)
namespace GlobalTheory.UAut.NoLower
end GlobalTheory.UAut.NoLower


