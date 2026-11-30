-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_star_io__65075d5497d5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:59:16.752362+00:00
-- url     : https://prove2.me/submissions/af8b78d0-c283-4c01-a47d-25ade78c0283

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ}
variable {S : Type} [Fintype S] [DecidableEq S]
omit [Algebra ℂ A]
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution (x : A) : star (io x : SlopeTestRemainingChoices S A) = io (star x) := by
  ext i j
  simp only [io, Matrix.scalar_apply, Matrix.star_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h), star_zero]
end Formalism.FourierDecayAlt.P.NormalFormRelations
