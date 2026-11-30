-- Prove2me | solution 1 for GlobalTheory.CubeFib.derivation_mem_pow_smul_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:40:18.175669+00:00
-- url     : https://prove2.me/submissions/a955b767-8b17-4f97-a53f-62e22a9ce2a9

import Mathlib
import Definitions.hex_2e.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPthRootOfDerivationZeroStatement
import Definitions.hex_7a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPowEqFractionRingOfPderivEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.CubeFib
namespace GlobalTheory.CubeFib
theorem _root_.solution {R A M : Type} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module A M] [Module R M] (D : Derivation R A M) (I : Ideal A) (m : ℕ) :
    ∀ a ∈ I ^ (m + 1), D a ∈ (I ^ m • ⊤ : Submodule A M) := by
  induction m with
  | zero => intro a _; simp
  | succ m ih =>
    intro a ha
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro x hx y hy
      rw [Derivation.leibniz]
      refine add_mem (Submodule.smul_mem_smul hx Submodule.mem_top) ?_
      rw [pow_succ', ← smul_eq_mul, Submodule.smul_assoc]
      exact Submodule.smul_mem_smul hy (ih x hx)
    · intro x y hx hy
      rw [map_add]; exact add_mem hx hy
end GlobalTheory.CubeFib
