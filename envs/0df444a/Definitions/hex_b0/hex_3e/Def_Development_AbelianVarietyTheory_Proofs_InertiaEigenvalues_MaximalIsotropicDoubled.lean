-- Prove2me | Definitions.hex_b0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaximalIsotropicDoubled
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaximalIsotropicDoubled
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:40:04.926472+00:00
-- url     : https://prove2.me/theorems/b03e6014-774a-5e53-bd3d-6c329d1f85b0
-- title:
--   Maximal Isotropic Doubled
-- statement:
--   Definitions and structural lemmas for Maximal Isotropic Doubled, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MaximalIsotropicDoubled.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
namespace GlobalTheory.Doubling
variable {E : Type} [Field E] {r : ℕ}
def conjSub (c : E ≃+* E) (S : Submodule E (Fin r → E)) : Submodule E (Fin r → E) where
  carrier := {w | (fun i => c (w i)) ∈ S}
  add_mem' := by
    intro a b ha hb
    have := S.add_mem ha hb
    simpa [Set.mem_setOf_eq, Pi.add_def] using this
  zero_mem' := by
    have h0 : (fun i => c ((0 : Fin r → E) i)) = 0 := by funext i; simp
    change (fun i => c ((0 : Fin r → E) i)) ∈ S
    rw [h0]
    exact S.zero_mem
  smul_mem' := by
    intro t a ha
    have := S.smul_mem (c t) ha
    simpa [Set.mem_setOf_eq, Pi.smul_def] using this
end GlobalTheory.Doubling


