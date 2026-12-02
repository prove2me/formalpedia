-- Prove2me | Definitions.hex_31.hex_cf.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocalHeightDeterminant
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocalHeightDeterminant
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T09:37:12.244007+00:00
-- url     : https://prove2.me/theorems/31cf4f88-1e6d-5125-8ce8-972c9d39ca28
-- title:
--   Local Height Determinant
-- statement:
--   Definitions and structural lemmas for Local Height Determinant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LocalHeightDeterminant.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable def UpperTheory.Reformulated.B.LocalHeightDeterminant.locHeight.{u_1} :
    {E : Type u_1} → [inst : NormedField E] → {n : ℕ} → GL (Fin n) E → ℝ :=
    fun {E : Type u_1} [NormedField E] {n : ℕ} (g : GL (Fin n) E) ↦
      Max.max (1 : ℝ)
        (↑(Finset.univ.sup fun (p : Fin n × Fin n) ↦
              Max.max ‖(↑g : Matrix (Fin n) (Fin n) E) p.1 p.2‖₊ ‖(↑g⁻¹ : Matrix (Fin n) (Fin n) E) p.1 p.2‖₊) :
          ℝ)


