-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.SRel.eU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:45:59.363998+00:00
-- url     : https://prove2.me/submissions/50cd4857-06cb-409e-88a4-34fc69778a5d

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
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.NormalFormRelations.SRel
theorem _root_.solution (a : S) (i j : Fin 2) : (R.mat (Ix S)).r (Wd.eU a i j) (Wd.eU a i j) := fun x y => by
  simp only [Wd.eU, Matrix.of_apply]; exact ite _ R.one R.zero
end Formalism.FourierDecayAlt.P.NormalFormRelations.SRel
