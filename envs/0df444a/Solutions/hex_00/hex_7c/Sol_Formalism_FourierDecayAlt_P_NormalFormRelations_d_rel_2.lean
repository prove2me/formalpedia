-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NormalFormRelations.d_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:38:58.126178+00:00
-- url     : https://prove2.me/submissions/465c2d5a-b7e1-4352-b812-a55f9b03cebe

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
    {f : FrameData S A} {f' : FrameData S A'} (h : FrRel R I f f') : (R.mat (Ix S)).r (f.d L) (f'.d L') := by
  unfold FrameData.d
  rw [h.N]
  exact SRel.mul _ (SRel.pow (SRel.io (R.mul (R.mul hL.ζ hL.ζb) hL.GGi)) _) h.c
end Formalism.FourierDecayAlt.P.NormalFormRelations
