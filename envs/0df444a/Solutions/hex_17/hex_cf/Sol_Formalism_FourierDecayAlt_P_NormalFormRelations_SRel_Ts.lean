-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.SRel.Ts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:06:32.964724+00:00
-- url     : https://prove2.me/submissions/4cd11a49-bfe5-4021-9ec4-c52ae9dae27f

import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Theorems.hex_d0.hex_d3.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_SRel_algMap
import Theorems.hex_16.hex_a6.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_SRel_m2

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
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.NormalFormRelations.SRel
theorem _root_.solution {σ : Wd.Site A} {σ' : Wd.Site A'} (h : R.Site σ σ') (Y : ℂ) :
    (R.mat (Fin 2)).r (Wd.Ts σ Y) (Wd.Ts σ' Y) :=
  m2 (R.add (algMap Y) h.1) (neg h.2.1) h.2.2 R.zero
end Formalism.FourierDecayAlt.P.NormalFormRelations.SRel
