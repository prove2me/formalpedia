-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.d_rel
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T05:38:11.469637+00:00
-- url     : https://prove2.me/submissions/eb82da6d-6ca4-4030-a715-d690b9627ace

import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
end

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
omit [StarModule ℂ A] [StarModule ℂ A']
theorem _root_.solution {R : SRel A A'} {I : Set ℂ} {L : LevelData A r} {L' : LevelData A' r} (hL : FnRel R L L')
    {f : FrameData S A} {f' : FrameData S A'} (h : FrRel R I f f') : (R.mat (Ix S)).r (f.d L) (f'.d L')  := by
  unfold Formalism.FourierDecayAlt.Fr.FrameData.d Formalism.FourierDecayAlt.Fr.wt
  rw [h.N]
  have hw : (R.mat (Wd.Ix S)).r (Wd.io (L.ζ * L.ζb * L.GGi)) (Wd.io (L'.ζ * L'.ζb * L'.GGi)) :=
    SRel.io (R.mul (R.mul hL.ζ hL.ζb) hL.GGi)
  have pw : ∀ n, (R.mat (Wd.Ix S)).r (Wd.io (L.ζ * L.ζb * L.GGi) ^ n) (Wd.io (L'.ζ * L'.ζb * L'.GGi) ^ n) := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero]; exact (R.mat _).one
    | succ n ih => rw [pow_succ, pow_succ]; exact (R.mat _).mul ih hw
  exact (R.mat _).mul (pw _) h.c

