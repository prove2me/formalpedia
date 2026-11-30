-- Prove2me | Definitions.hex_e7.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_ExistsMulOfRangeLe
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_ExistsMulOfRangeLe
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:39:25.181262+00:00
-- url     : https://prove2.me/theorems/e7c74f29-7d2b-4f6a-b85b-4c4daea8d885
-- title:
--   Exists Mul Of Range Le
-- statement:
--   Definitions and structural lemmas for Exists Mul Of Range Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/ExistsMulOfRangeLe.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PI.SupportDatumW
open Matrix
def CokDet : Prop := ∀ (R : Type) [CommRing R] (n : ℕ) (Z Z' : Matrix (Fin n) (Fin n) R),
  Z.det ∈ nonZeroDivisors R → Z'.det ∈ nonZeroDivisors R →
  Nonempty (((Fin n → R) ⧸ LinearMap.range Z.mulVecLin) ≃ₗ[R]
    ((Fin n → R) ⧸ LinearMap.range Z'.mulVecLin)) →
  ∃ u : Rˣ, Z'.det = u * Z.det
section
variable {R : Type} [CommRing R]
end
end PI.SupportDatumW


