-- Prove2me | solution 1 for Formalism.IndefR.Lift.IsBu.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:41:16.097049+00:00
-- url     : https://prove2.me/submissions/d2d976a1-7d68-4a45-af0b-39a03d7942ea

import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.IndefR Formalism.IndefR.Lift
variable {M N Mu : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
namespace Formalism.IndefR.Lift
namespace IsBu
theorem _root_.solution {dn : M →ₗ[ℂ] N} {V0 : Submodule ℂ M} {Bt : Mu → V0 → ℂ} {B B' : Mu → N → ℂ}
    (h : IsBu dn V0 Bt B) (h' : IsBu dn V0 Bt B') (φ : Mu) {y : N}
    (hy : y ∈ LinearMap.range (iota dn V0)) : B φ y = B' φ y := by
  obtain ⟨q, rfl⟩ := LinearMap.mem_range.mp hy
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [h φ x, h' φ x]
end IsBu
end Formalism.IndefR.Lift
