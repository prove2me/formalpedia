-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.ofWord_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:52:16.294343+00:00
-- url     : https://prove2.me/submissions/8dc1c763-584f-4b9b-a5c9-77f781bac27b

import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Theorems.hex_5a.hex_55.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_plus_rel
import Theorems.hex_07.hex_9d.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_minus_rel
import Theorems.hex_cd.hex_37.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_start_rel
import Theorems.hex_f1.hex_b4.Thm_Formalism_FourierDecayAlt_P_frame_of_recursive_word


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
variable {A A' : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Ring A'] [StarRing A'] [Algebra ℂ A']
  [StarModule ℂ A'] {S : Type} [Fintype S] [DecidableEq S] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution {R : SRel A A'} (hR : R.InvClosed) {L : LevelData A r} {L' : LevelData A' r} (hL : FnRel R L L')
    (hSL : IsStarLevel L) (hSL' : IsStarLevel L')
    {st : Start A} {st' : Start A'} (hs : IsLevelStart L st) (hs' : IsLevelStart L' st') (hq : st.q = st'.q)
    (hi : st.inv = st'.inv) (hQ : ∀ Y, star Y = Y → (R.mat (Fin 2)).r (st.QQ Y) (st'.QQ Y))
    (w : List (Letter ℂ S)) (hw : AdmRec L st w) :
    AdmRec L' st' w ∧ FrRel R st.inv (ofWord L st w) (ofWord L' st' w) := by
  induction w with
  | nil => exact ⟨trivial, start_rel hR hL hs hs' hq hi hQ⟩
  | cons l w ih =>
    obtain ⟨h0, hsl, hre, hY, hY1, hq'⟩ := hw
    obtain ⟨h0', h⟩ := ih h0
    have hf := frame_of_recursive_word A S r L st w hSL hs h0
    have hf' := frame_of_recursive_word A' S r L' st' w hSL' hs' h0'
    refine ⟨⟨h0', hsl, hre, h.inv ▸ hY, h.inv ▸ hY1, by rw [← h.inv, ← h.q]; exact hq'⟩, ?_⟩
    by_cases hp : l.plus = true
    · simp only [ofWord, hp, if_true]
      exact plus_rel hL h hf hf' _ hre hY hY1
    · simp only [ofWord, hp] at hq' ⊢
      exact minus_rel hL h hf hf' _ hre hY hq'.1
end Formalism.FourierDecayAlt.P.NormalFormRelations
