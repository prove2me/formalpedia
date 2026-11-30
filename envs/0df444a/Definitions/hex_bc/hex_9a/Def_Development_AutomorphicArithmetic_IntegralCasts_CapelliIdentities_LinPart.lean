-- Prove2me | Definitions.hex_bc.hex_9a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LinPart
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LinPart
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:39:03.158786+00:00
-- url     : https://prove2.me/theorems/bc9aac94-ca5f-51cd-8b8b-a8bb02ab9251
-- title:
--   Lin Part
-- statement:
--   Definitions and structural lemmas for Lin Part, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LinPart.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable def UpperTheory.Reformulated.B.ComplexLinearPart.linPart :
    {a b : ℕ} → ((Fin a → ℂ) →ₗ[ℝ] Fin b → ℂ) → (Fin a → ℂ) →ₗ[ℂ] Fin b → ℂ :=
  fun {a b} T =>
    { toFun := fun v => (1 / 2 : ℂ) • (T v - Complex.I • T (Complex.I • v))
      map_add' := fun v w => by
        simp only [smul_add, map_add]
        module
      map_smul' := fun c v => by
        have hc : ∀ {n : ℕ} (x : Fin n → ℂ), c • x = c.re • x + c.im • (Complex.I • x) := by
          intro n x
          ext j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
          rw [← mul_assoc, ← add_mul, Complex.re_add_im]
        have hI : Complex.I • Complex.I • v = -v := by
          rw [smul_smul, Complex.I_mul_I, neg_one_smul]
        have h1 : T (c • v) = c.re • T v + c.im • T (Complex.I • v) := by
          rw [hc v, T.map_add, T.map_smul, T.map_smul]
        have h2 : T (Complex.I • c • v) = c.re • T (Complex.I • v) - c.im • T v := by
          rw [smul_comm Complex.I c v, hc (Complex.I • v), hI, T.map_add, T.map_smul, T.map_smul,
            map_neg, smul_neg, sub_eq_add_neg]
        rw [h1, h2, RingHom.id_apply]
        ext j
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
        conv_rhs => rw [← Complex.re_add_im c]
        linear_combination (1 / 2 : ℂ) * c.im * T (Complex.I • v) j * Complex.I_mul_I }


