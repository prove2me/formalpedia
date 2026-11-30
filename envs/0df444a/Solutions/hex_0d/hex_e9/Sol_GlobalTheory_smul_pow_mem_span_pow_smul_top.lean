-- Prove2me | solution 1 for GlobalTheory.smul_pow_mem_span_pow_smul_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:36:38.451304+00:00
-- url     : https://prove2.me/submissions/fe3ed235-edf1-4231-9f41-b0a9ddf2dd45

import Mathlib
import Definitions.hex_11.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmulPowMemSpanPowSmulTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped PowerSeries Pointwise
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {O M : Type} [CommRing O] [AddCommGroup M] [Module O M]
    (l : O) (j n : ℕ) (x : M) (h : n ≤ j) :
    l ^ j • x ∈ (Ideal.span {l}) ^ n • (⊤ : Submodule O M) := by
  rw [Ideal.span_singleton_pow]
  have e : l ^ j • x = l ^ n • (l ^ (j - n) • x) := by
    rw [smul_smul, ← pow_add, Nat.add_sub_cancel' h]
  rw [e]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
end GlobalTheory
