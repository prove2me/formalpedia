-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.M2.star_kapL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:14:48.393989+00:00
-- url     : https://prove2.me/submissions/dd11e428-e52b-442f-9cda-4c484ca1368c

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Theorems.hex_a5.hex_f3.Thm_Formalism_FourierDecayAlt_P_TLA_M2_star_fns
import Theorems.hex_0d.hex_18.Thm_Formalism_FourierDecayAlt_P_TLA_M2_io_star
import Theorems.hex_8c.hex_a0.Thm_Formalism_FourierDecayAlt_P_Fr5_io_star
import Theorems.hex_82.hex_fa.Thm_Formalism_FourierDecayAlt_P_Fr8_io_star
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_f1.hex_19.Thm_Formalism_FourierDecayAlt_P_Wd11_io_star


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.M2
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ} {S : Type} [Fintype S]
  [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.TLA.M2
theorem _root_.solution (L : LevelData A r) (hL : IsStarLevel L) :
    star (kapL L : SlopeTestRemainingChoices S A) = io (L.ζ * L.ζbi * L.GGi) := by
  obtain ⟨-, h2, h3, -, -, h6⟩ := star_fns L hL
  have hc1 : L.ζbi * L.ζ = L.ζ * L.ζbi := L.fns_comm _ (by simp) _ (by simp)
  have hc2 : L.GGi * L.ζ = L.ζ * L.GGi := L.fns_comm _ (by simp) _ (by simp)
  have hc3 : L.GGi * L.ζbi = L.ζbi * L.GGi := L.fns_comm _ (by simp) _ (by simp)
  unfold kapL
  rw [io_star]
  congr 1
  rw [star_mul, star_mul, h2, h3, h6, hc1, ← mul_assoc, hc2, mul_assoc, hc3, ← mul_assoc]
end Formalism.FourierDecayAlt.P.TLA.M2
