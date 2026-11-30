-- Prove2me | solution 1 for GlobalTheory.HatNF.Den.raising_mul_D_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:41:26.943545+00:00
-- url     : https://prove2.me/submissions/af35c675-e140-49ac-9c46-45943a2cb28d

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersPassDiGIBoundedFactors
import Theorems.hex_8b.hex_1d.Thm_GlobalTheory_HatNF_Den_D_Di
import Theorems.hex_0b.hex_8d.Thm_GlobalTheory_HatNF_Den_drb_Di
import Theorems.hex_dd.hex_4b.Thm_GlobalTheory_HatNF_Den_Ahat_Di
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ba.hex_bd.Thm_Formalism_FourierDecayAlt_P_shiftConjugation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.Den
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
namespace GlobalTheory.HatNF.Den
theorem _root_.solution (Y : ℂ) : L.R0 Y * L.Di =
    L.Di * L.R0 (Y - 1) - L.TT • (L.Db * L.Di * L.ζbi * L.Di * L.Ahat (Y - 1)) := by
  have h := (Formalism.FourierDecayAlt.P.shiftConjugation A r L (Y - 1)).2.1
  rw [sub_add_cancel] at h
  have h2 : L.R0 Y = L.Di * L.R0 (Y - 1) * L.D - algebraMap ℂ A L.TT * (L.Drb * L.Di * L.Ahat Y) :=
    eq_sub_of_add_eq h.symm
  have e2 : L.Drb * L.Di * L.Ahat Y * L.Di = L.Db * L.Di * L.ζbi * L.Di * L.Ahat (Y - 1) := by
    rw [mul_assoc (L.Drb * L.Di) (L.Ahat Y) L.Di, Ahat_Di, drb_Di, ← mul_assoc (L.Db * L.Di * L.ζbi) L.Di]
  rw [h2, sub_mul, mul_assoc (L.Di * L.R0 (Y - 1)) L.D L.Di, D_Di, mul_one,
    mul_assoc (algebraMap ℂ A L.TT) (L.Drb * L.Di * L.Ahat Y) L.Di, e2, ← Algebra.smul_def]
end GlobalTheory.HatNF.Den
