-- Prove2me | Definitions.hex_75.hex_6a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SpecialLinearTensor
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SpecialLinearTensor
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T18:21:14.156816+00:00
-- url     : https://prove2.me/theorems/756a6874-6af6-5626-a268-295cd5e62074
-- title:
--   Special Linear Tensor
-- statement:
--   Definitions and structural lemmas for Special Linear Tensor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SpecialLinearTensor.lean

import Mathlib
import Definitions.hex_9a.hex_92.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SpecialLinearMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable def UpperTheory.Reformulated.B.SpecialLinearTensor.sl :
    {I : Type} →
      [Fintype I] →
        [dI : DecidableEq I] →
          {W : I → Type} →
            [inst : (i : I) → AddCommGroup (W i)] →
              [inst_1 : (i : I) → _root_.Module ℂ (W i)] →
                (v : I) → ((i : I) → Module.Dual ℂ (W i)) → (PiTensorProduct ℂ fun (i : I) ↦ W i) →ₗ[ℂ] W v :=
    fun {I : Type} [Fintype I] [DecidableEq I] {W : I → Type} [(i : I) → AddCommGroup (W i)]
        [(i : I) → _root_.Module ℂ (W i)] (v : I) (f : (i : I) → Module.Dual ℂ (W i)) ↦
      (PiTensorProduct.lift : MultilinearMap ℂ W (W v) → (PiTensorProduct ℂ fun (i : I) ↦ W i) →ₗ[ℂ] W v)
        (UpperTheory.Reformulated.B.SpecialLinearMap.slM v f)


