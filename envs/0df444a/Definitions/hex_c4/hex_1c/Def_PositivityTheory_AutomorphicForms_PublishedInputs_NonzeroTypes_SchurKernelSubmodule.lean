-- Prove2me | Definitions.hex_c4.hex_1c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_SchurKernelSubmodule
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_SchurKernelSubmodule
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T21:05:21.356485+00:00
-- url     : https://prove2.me/theorems/c41c317e-8846-5e66-b6f8-445649fa149f
-- title:
--   Schur Kernel Submodule
-- statement:
--   Definitions and structural lemmas for Schur Kernel Submodule, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/SchurKernelSubmodule.lean

import Definitions.hex_33.hex_61.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_SmoothRepIrreducibleSubcontainingVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.NonzeroTypeTheory
namespace SchurKernelSubmodule
def kerSub {K : Type} [Group K] {d : ℕ} (ξ : Representation ℂ K (Fin d → ℂ)) {W : Type} [AddCommGroup W]
    [Module ℂ W] (ρ : Representation ℂ K W) (g : (Fin d → ℂ) →ₗ[ℂ] W)
    (hint : ∀ k v, g (ξ k v) = ρ k (g v)) : Subrepresentation ξ :=
  ⟨LinearMap.ker g, fun k v hv => by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [hint, hv, map_zero]⟩
end SchurKernelSubmodule
end UpperTheory.NonzeroTypeTheory


