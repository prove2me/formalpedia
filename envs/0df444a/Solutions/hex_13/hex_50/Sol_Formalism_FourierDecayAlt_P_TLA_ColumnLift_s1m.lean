-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.ColumnLift.s1m
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:44:45.35735+00:00
-- url     : https://prove2.me/submissions/daffc6d8-680e-4d73-bdf8-77f25cdc46f5

import Definitions.hex_16.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinusId
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_36.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LetterLiftOfParts
import Theorems.hex_98.hex_61.Thm_Formalism_FourierDecayAlt_P_TLA_ColumnLift_fnc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.ColumnLift
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.TLA.L1
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.TLA.ColumnLift
theorem _root_.solution (L : LevelData A r) : L.ζi * L.GG * (L.ζ * L.ζbi * L.GGi) = L.ζbi := by
  have h1 : L.GG * L.ζ = L.ζ * L.GG := fnc L (by simp [zfns]) (by simp [zfns])
  have h2 : L.GG * L.ζbi = L.ζbi * L.GG := fnc L (by simp [zfns]) (by simp [zfns])
  calc L.ζi * L.GG * (L.ζ * L.ζbi * L.GGi)
      = L.ζi * (L.GG * L.ζ) * L.ζbi * L.GGi := by simp only [mul_assoc]
    _ = L.ζi * L.ζ * (L.GG * L.ζbi) * L.GGi := by rw [h1]; simp only [mul_assoc]
    _ = L.ζi * L.ζ * L.ζbi * (L.GG * L.GGi) := by rw [h2]; simp only [mul_assoc]
    _ = L.ζbi := by rw [L.ζi_ζ, L.GG_GGi, one_mul, mul_one]
end Formalism.FourierDecayAlt.P.TLA.ColumnLift
