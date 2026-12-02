-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NormalFormRelations.di_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:38:59.296151+00:00
-- url     : https://prove2.me/submissions/53b37446-e7e1-460c-a198-53eb96294b16

import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Theorems.hex_49.hex_c9.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_SRel_pow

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
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution {R : SRel A A'} {I : Set ℂ} {L : LevelData A r} {L' : LevelData A' r} (hL : FnRel R L L')
    {f : FrameData S A} {f' : FrameData S A'} (h : FrRel R I f f') : (R.mat (Ix S)).r (f.di L) (f'.di L') := by
  unfold FrameData.di
  rw [h.N]
  exact SRel.mul _ h.ci (SRel.pow (SRel.io (R.mul (R.mul hL.GG hL.ζi) hL.ζbi)) _)
end Formalism.FourierDecayAlt.P.NormalFormRelations
