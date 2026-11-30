-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.di_rel
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T05:38:11.958803+00:00
-- url     : https://prove2.me/submissions/27ff9bd5-4be1-48d4-a746-0d55085801d4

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
    {f : FrameData S A} {f' : FrameData S A'} (h : FrRel R I f f') : (R.mat (Ix S)).r (f.di L) (f'.di L')  := by
  unfold Formalism.FourierDecayAlt.Fr.FrameData.di Formalism.FourierDecayAlt.Fr.wti
  rw [h.N]
  have hw : (R.mat (Wd.Ix S)).r (Wd.io (L.GG * L.ζi * L.ζbi)) (Wd.io (L'.GG * L'.ζi * L'.ζbi)) :=
    SRel.io (R.mul (R.mul hL.GG hL.ζi) hL.ζbi)
  have pw : ∀ n, (R.mat (Wd.Ix S)).r (Wd.io (L.GG * L.ζi * L.ζbi) ^ n) (Wd.io (L'.GG * L'.ζi * L'.ζbi) ^ n) := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero]; exact (R.mat _).one
    | succ n ih => rw [pow_succ, pow_succ]; exact (R.mat _).mul ih hw
  exact (R.mat _).mul h.ci (pw _)

