-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.x_nzd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:23:24.759368+00:00
-- url     : https://prove2.me/submissions/2d6f90a6-eb62-4bdc-9028-c0a4ba559eb5

import Definitions.hex_9b.hex_45.Def_Formalism_WachLatticeTwists_SandwichH1Classes_InvariantsOfTwistedModule
import Definitions.hex_ba.hex_7a.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_CyclotomicInvariantsZeroStatement
import Definitions.hex_59.hex_c5.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_H0WeightInvariants
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0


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
theorem _root_.solution {ℓ : ℕ} [Fact ℓ.Prime] (R : Setup ℓ) {r M0 h0 : ℕ} (F : R.Facts r M0 h0) :
    ∀ a : R.OC, R.ϑ (R.jA R.x) * a = 0 → a = 0 := by
  have hℓ : ℓ.Prime := Fact.out
  have hN : 1 ≤ ℓ ^ n0 ℓ (M0 + h0) * (ℓ - 1) :=
    Nat.mul_pos (pow_pos hℓ.pos _) (Nat.sub_pos_of_lt hℓ.one_lt)
  intro a ha
  apply F.lnzd
  obtain ⟨N, hN'⟩ := Nat.exists_eq_add_of_le hN
  rw [← F.thx, hN', add_comm, pow_succ]
  calc R.ϑ (R.jA R.x) ^ N * R.ϑ (R.jA R.x) * R.c * a
      = R.ϑ (R.jA R.x) ^ N * R.c * (R.ϑ (R.jA R.x) * a) := by ring
    _ = 0 := by rw [ha, mul_zero]
end Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
