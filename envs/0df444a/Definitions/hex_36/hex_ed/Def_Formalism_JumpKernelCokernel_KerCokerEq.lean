-- Prove2me | Definitions.hex_36.hex_ed.Def_Formalism_JumpKernelCokernel_KerCokerEq
-- name    : Formalism_JumpKernelCokernel_KerCokerEq
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T18:14:45.058982+00:00
-- url     : https://prove2.me/theorems/36ed6e17-7859-4a17-9763-5df4909e06bd
-- title:
--   Ker Coker Eq
-- statement:
--   Definitions and structural lemmas for Ker Coker Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/KerCokerEq.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.KernelCokernelLengths
def KerCokerEq : Prop :=
  ∀ (O : Type) [CommRing O] (M : Type) [AddCommGroup M] [Module O M], Module.length O M ≠ ⊤ →
    ∀ f : Module.End O M, Module.length O (LinearMap.ker f) = Module.length O (M ⧸ LinearMap.range f)
def CokerSurj : Prop :=
  ∀ (O : Type) [CommRing O] (M M' : Type) [AddCommGroup M] [Module O M] [AddCommGroup M']
    [Module O M'] (f : Module.End O M) (f' : Module.End O M') (g : M →ₗ[O] M'),
    Function.Surjective g → g ∘ₗ f = f' ∘ₗ g →
      Module.length O (M' ⧸ LinearMap.range f') ≤ Module.length O (M ⧸ LinearMap.range f)
end Formalism.KernelCokernelLengths


