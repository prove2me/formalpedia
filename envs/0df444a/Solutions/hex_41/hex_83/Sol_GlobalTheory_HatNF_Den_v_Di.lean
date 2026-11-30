-- Prove2me | solution 1 for GlobalTheory.HatNF.Den.v_Di
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:59:34.764732+00:00
-- url     : https://prove2.me/submissions/650745b3-621c-4e1e-86be-a7d37cbee246

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersPassDiGIBoundedFactors
import Theorems.hex_9f.hex_78.Thm_Formalism_FourierDecayAlt_P_RuleGD_comm_prod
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
theorem _root_.solution (Y : ℂ) : Commute L.Di (L.Ahatv Y) ∧ Commute L.Di (L.R0v Y) := by
  have h := (Formalism.FourierDecayAlt.P.shiftConjugation A r L Y).2.2.2.2.2
  have hci : ∀ l, L.ci l * L.Ahatv Y = L.Ahatv Y * L.ci l ∧ L.ci l * L.R0v Y = L.R0v Y * L.ci l :=
    fun l => h _ (by simp)
  have hzi := h L.ζi (by simp)
  have a1 : Commute L.Dri (L.Ahatv Y) :=
    (Formalism.FourierDecayAlt.P.RuleGD.comm_prod L.ci (L.Ahatv Y) fun i => ((hci i).1).symm).symm
  have a2 : Commute L.Dri (L.R0v Y) :=
    (Formalism.FourierDecayAlt.P.RuleGD.comm_prod L.ci (L.R0v Y) fun i => ((hci i).2).symm).symm
  exact ⟨(show Commute L.ζi (L.Ahatv Y) from hzi.1).mul_left a1,
    (show Commute L.ζi (L.R0v Y) from hzi.2).mul_left a2⟩
end GlobalTheory.HatNF.Den
