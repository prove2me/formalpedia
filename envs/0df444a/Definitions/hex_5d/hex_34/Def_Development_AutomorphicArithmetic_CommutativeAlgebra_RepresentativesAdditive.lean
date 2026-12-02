-- Prove2me | Definitions.hex_5d.hex_34.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RepresentativesAdditive
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_RepresentativesAdditive
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T10:39:31.658839+00:00
-- url     : https://prove2.me/theorems/5d340c56-11f9-57ea-91f2-ce4cfb9cc425
-- title:
--   Representatives Additive
-- statement:
--   Definitions and structural lemmas for Representatives Additive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/RepresentativesAdditive.lean

import Mathlib
import Definitions.hex_fd.hex_49.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SlopeTestRemainingChoices
import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_06.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Divisors_E5
import Definitions.hex_aa.hex_b0.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_CohomologyRepresentatives
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Et
end


