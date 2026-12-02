-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NormalFormRelations.star_lowering_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:39:24.335753+00:00
-- url     : https://prove2.me/submissions/f521c017-ee6a-49ca-9f2f-a5fd860120a2

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Theorems.hex_29.hex_86.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cl_comm
import Theorems.hex_35.hex_3a.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_c__9bf82722a61d
import Theorems.hex_49.hex_19.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cGGi
import Theorems.hex_1f.hex_45.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_star_facts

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
variable [StarModule ℂ A] {S : Type} [Fintype S] [DecidableEq S]
variable {L : LevelData A r} {st : Start A} {B K : Subalgebra ℂ A}
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution (hS : IsStarLevel L) {Y : ℂ} (hY : star Y = Y) : star (L.l0 (Y - 1)) = L.m0 Y := by
  obtain ⟨e1, -, e3⟩ := star_facts hS
  have e : star (Y - 1 + 1 / 2) = Y - 1 / 2 := by
    rw [star_add, star_sub, hY, star_one, star_div₀, star_one, star_ofNat]; ring
  rw [LevelData.l0, LevelData.m0, ← Algebra.smul_def, ← Algebra.smul_def, star_sub, star_neg, hS.2.1, star_smul, e,
    star_mul, e1, e3, (cl_comm L (cGGi L) (cζ L)).eq]
end Formalism.FourierDecayAlt.P.NormalFormRelations
