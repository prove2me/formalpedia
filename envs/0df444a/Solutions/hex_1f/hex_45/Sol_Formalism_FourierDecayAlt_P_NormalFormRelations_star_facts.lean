-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.star_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:26:56.752685+00:00
-- url     : https://prove2.me/submissions/3a45243b-335c-4dc7-945d-f189df6c1fda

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
variable [StarModule ℂ A] {S : Type} [Fintype S] [DecidableEq S]
variable {L : LevelData A r} {st : Start A} {B K : Subalgebra ℂ A}
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution (hS : IsStarLevel L) : star L.ζb = L.ζ ∧ star L.ζi = L.ζbi ∧ star L.GGi = L.GGi := by
  obtain ⟨h1, -, h3⟩ := hS
  have e1 : star L.ζb = L.ζ := by rw [← h1, star_star]
  have eG : star L.GG = L.GG := by
    rw [L.GG_def, star_sub, star_mul, h1, e1, ← algebraMap_star_comm, h3]
  refine ⟨e1, ?_, ?_⟩
  · calc star L.ζi = star L.ζi * (star L.ζ * L.ζbi) := by rw [h1, L.ζb_ζbi, mul_one]
      _ = L.ζbi := by rw [← mul_assoc, ← star_mul, L.ζ_ζi, star_one, one_mul]
  · calc star L.GGi = star L.GGi * (star L.GG * L.GGi) := by rw [eG, L.GG_GGi, mul_one]
      _ = L.GGi := by rw [← mul_assoc, ← star_mul, L.GG_GGi, star_one, one_mul]
end Formalism.FourierDecayAlt.P.NormalFormRelations
