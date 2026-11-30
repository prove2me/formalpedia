-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.betaAB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:34:36.144978+00:00
-- url     : https://prove2.me/submissions/36512848-2627-4b7d-95cf-91fbb94a78d5

import Definitions.hex_62.hex_cd.Def_Formalism_WachLatticeTwists_SandwichH1Classes_PerturbationForScalarTwist
import Definitions.hex_04.hex_e6.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_MatrixMapH1EqOnH1
import Definitions.hex_9d.hex_26.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_LevelOneComputationZero
import Theorems.hex_c5.hex_1d.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_betaCount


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
theorem _root_.solution : StatBetaAB := by
  intro ℓ hℓ s e hs
  by_cases he : e = 0
  · subst he
    simp only [bR, aR, beta, if_true, Nat.factorial_zero, padicValNat.one, mul_zero, add_zero]
    omega
  · have h1 : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr he
    rw [← betaCount ℓ hℓ s e h1]
    simp only [bR, aR, if_neg he]
    obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le hs
    push_cast
    simp only [Nat.add_sub_cancel_left]
    ring
end Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
