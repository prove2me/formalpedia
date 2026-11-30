-- Prove2me | Definitions.hex_08.hex_54.Def_Formalism_PeriodIntegrals_MinkowskiQ
-- name    : Formalism_PeriodIntegrals_MinkowskiQ
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T02:11:17.768796+00:00
-- url     : https://prove2.me/theorems/08540cb4-5925-416d-ab2f-26e4b805291f
-- title:
--   Minkowski Q
-- statement:
--   Definitions and structural lemmas for Minkowski Q, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/MinkowskiQ.lean

import Mathlib
import Definitions.hex_d4.hex_01.Def_Formalism_PeriodIntegrals_Minkowski
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PI
def FiniteConjIntegral : Prop :=
  ∀ (N : ℕ) (G : Subgroup (Matrix.GeneralLinearGroup (Fin N) ℚ)), Finite G →
    ∃ P : Matrix.GeneralLinearGroup (Fin N) ℚ, ∀ g ∈ G, ∃ h : Matrix.GeneralLinearGroup (Fin N) ℤ,
      P * g * P⁻¹ = Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ) h
def MinkowskiBoundQ : Prop :=
  ∀ (N : ℕ) (G : Subgroup (Matrix.GeneralLinearGroup (Fin N) ℚ)), Finite G →
    Nat.card G ∣ minkowskiM N
end PI


