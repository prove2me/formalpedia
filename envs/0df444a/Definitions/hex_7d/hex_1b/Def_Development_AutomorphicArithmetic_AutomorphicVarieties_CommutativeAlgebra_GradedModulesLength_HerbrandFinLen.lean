-- Prove2me | Definitions.hex_7d.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_HerbrandFinLen
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_HerbrandFinLen
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T14:39:15.48795+00:00
-- url     : https://prove2.me/theorems/7d1b5cac-e412-5058-85ee-9019cdb768d8
-- title:
--   Herbrand Fin Len
-- statement:
--   Definitions and structural lemmas for Herbrand Fin Len, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GradedModulesLength/HerbrandFinLen.lean

import Definitions.hex_dc.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_ToDegInjective
import Definitions.hex_b8.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_LengthQuotientSpanEqFinsumValuation
import Definitions.hex_6e.hex_3a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_SnakeLen
import Definitions.hex_a5.hex_0b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_LengthExact
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthRestrictScalarsEqSumInertiaDegOfSubset
import Theorems.hex_6f.hex_29.Thm_P2M_UpperTheory_V_abelian__snake_len_78375eef1956

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Filter Formalism.MainNotions.V.Pf.V2.Calc UpperTheory.V.Alg UpperTheory.V.Alg.M
open UpperTheory.V.abelian₂ (invLen coinvLen snake_len)
open scoped Pointwise


