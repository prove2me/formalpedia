-- Prove2me | Definitions.hex_c2.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ResidueLatticeCount_UnderEqOfNotCoprime
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ResidueLatticeCount_UnderEqOfNotCoprime
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-22T20:30:26.779859+00:00
-- url     : https://prove2.me/theorems/c234dae4-ab61-4a72-b6d7-f2ef0e2fd7a6
-- title:
--   Under Eq Of Not Coprime
-- statement:
--   Definitions and structural lemmas for Under Eq Of Not Coprime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ResidueLatticeCount/UnderEqOfNotCoprime.lean

import Mathlib
import Definitions.hex_04.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ResidueLatticeCount_FactorizationMultisetProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PI.Residue
open NumberField Ideal UniqueFactorizationMonoid
open scoped ENNReal
variable (E : Type*) [Field E] [NumberField E]
def primeSet : Set (Ideal (𝓞 E)) := {P | P.IsPrime ∧ P ≠ ⊥}
variable {E}
variable (E)
variable {E}
variable (E)
end PI.Residue


