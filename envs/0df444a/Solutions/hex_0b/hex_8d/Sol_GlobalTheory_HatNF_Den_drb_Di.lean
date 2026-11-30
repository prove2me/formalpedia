-- Prove2me | solution 1 for GlobalTheory.HatNF.Den.drb_Di
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:31:45.45259+00:00
-- url     : https://prove2.me/submissions/6fee66f6-4b2d-4d97-90f3-e70eadd136b2

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersPassDiGIBoundedFactors
import Theorems.hex_db.hex_25.Thm_GlobalTheory_HatNF_Den_of_fns
import Theorems.hex_7d.hex_b8.Thm_GlobalTheory_HatNF_Den_fm_comm
import Theorems.hex_b7.hex_4f.Thm_GlobalTheory_HatNF_Den_mDi
import Theorems.hex_98.hex_ca.Thm_P2M_Formalism_FourierDecayAlt_P_RuleGD_m__b_202003117e66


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
theorem _root_.solution : L.Drb * L.Di = L.Db * L.Di * L.ζbi := by
  have h : Commute L.ζb L.Di := fm_comm L (of_fns L (m_ζb L)) (mDi L)
  show L.Drb * L.Di = L.Drb * L.ζb * L.Di * L.ζbi
  rw [mul_assoc L.Drb L.ζb L.Di, h.eq, mul_assoc L.Drb (L.Di * L.ζb) L.ζbi, mul_assoc L.Di L.ζb L.ζbi,
    L.ζb_ζbi, mul_one]
end GlobalTheory.HatNF.Den
