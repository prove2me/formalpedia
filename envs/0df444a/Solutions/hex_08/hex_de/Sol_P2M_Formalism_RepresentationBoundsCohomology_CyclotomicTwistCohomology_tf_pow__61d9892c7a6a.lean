-- Prove2me | solution 1 for P2M_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_tf_pow__61d9892c7a6a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:21:42.560175+00:00
-- url     : https://prove2.me/submissions/07879e13-ba57-45bd-a0a3-8e982bc4d173

import Definitions.hex_62.hex_cd.Def_Formalism_WachLatticeTwists_SandwichH1Classes_PerturbationForScalarTwist
import Definitions.hex_04.hex_e6.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_MatrixMapH1EqOnH1
import Definitions.hex_9d.hex_26.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_LevelOneComputationZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
open Matrix Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Polynomial
namespace Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
theorem _root_.solution {ℓ : ℕ} [Fact ℓ.Prime] {V : Type} [AddCommGroup V] [Module ℤ_[ℓ] V]
    (h : ∀ x : V, (ℓ : ℤ_[ℓ]) • x = 0 → x = 0) (n : ℕ) (x : V) (hx : ((ℓ : ℤ_[ℓ]) ^ n) • x = 0) : x = 0 := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    apply ih
    rw [pow_succ', mul_smul] at hx
    exact h _ hx
end Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
