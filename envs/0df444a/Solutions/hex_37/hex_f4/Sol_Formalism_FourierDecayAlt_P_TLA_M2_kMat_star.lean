-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.M2.kMat_star
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:52:32.238447+00:00
-- url     : https://prove2.me/submissions/eb76a448-91f4-4fdd-b74c-451c78a2a3f5

import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.M2
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ}
variable {S : Type} [Fintype S] [DecidableEq S]
theorem _root_.solution {L : LevelData A r} {st : Start A} (h : IsLevelStart L st) {M : SlopeTestRemainingChoices S A} (hM : kMat st M) :
    kMat st (star M)  := by
  intro i j
  rw [Matrix.star_apply]
  have key : ∀ a ∈ Formalism.FourierDecayAlt.TL.kAlg st, star a ∈ Formalism.FourierDecayAlt.TL.kAlg st := by
    intro a ha
    refine Algebra.adjoin_induction (p := fun x _ => star x ∈ Formalism.FourierDecayAlt.TL.kAlg st) ?_ ?_ ?_ ?_ ha
    · rintro x (⟨Y, hs, rfl⟩ | ⟨Y, hY, hs, rfl⟩)
      · rw [h.x_star Y hs]
        exact Algebra.subset_adjoin (Or.inl ⟨Y, hs, rfl⟩)
      · have u := h.x_xi Y hY
        have e : star (st.xi Y) = st.xi Y := by
          have h1 : st.x Y * star (st.xi Y) = 1 := by
            have := congrArg star u.2
            rwa [star_mul, h.x_star Y hs, star_one] at this
          calc star (st.xi Y) = (st.xi Y * st.x Y) * star (st.xi Y) := by rw [u.2, one_mul]
            _ = st.xi Y := by rw [mul_assoc, h1, mul_one]
        rw [e]
        exact Algebra.subset_adjoin (Or.inr ⟨Y, hY, hs, rfl⟩)
    · intro z
      rw [← algebraMap_star_comm]
      exact Subalgebra.algebraMap_mem _ _
    · intro x y _ _ a b
      rw [star_add]; exact add_mem a b
    · intro x y _ _ a b
      rw [star_mul]; exact mul_mem b a
  exact key _ (hM j i)

