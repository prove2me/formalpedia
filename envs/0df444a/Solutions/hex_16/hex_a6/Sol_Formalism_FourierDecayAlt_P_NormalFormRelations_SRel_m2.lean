-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.SRel.m2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:44:27.624711+00:00
-- url     : https://prove2.me/submissions/b091979b-ab56-4c0a-b901-d7bc5e2b89b4

import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg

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
open Formalism.FourierDecayAlt.P.NormalFormRelations.SRel
variable {A A' : Type} [Ring A] [StarRing A] [Algebra ℂ A] [Ring A'] [StarRing A'] [Algebra ℂ A'] (R : SRel A A')
variable {R}
variable (R)
variable {R}
namespace Formalism.FourierDecayAlt.P.NormalFormRelations.SRel
theorem _root_.solution {a b c d : A} {a' b' c' d' : A'} (ha : R.r a a') (hb : R.r b b') (hc : R.r c c') (hd : R.r d d') :
    (R.mat (Fin 2)).r !![a, b; c, d] !![a', b'; c', d'] := by
  intro i j
  fin_cases i <;> fin_cases j <;> simpa
end Formalism.FourierDecayAlt.P.NormalFormRelations.SRel
