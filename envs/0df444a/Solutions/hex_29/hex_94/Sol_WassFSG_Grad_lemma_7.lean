-- Prove2me | solution 1 for WassFSG.Grad.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T17:18:30.142151+00:00
-- url     : https://prove2.me/submissions/8897a21e-1440-4676-8ab3-ea2f92640d7a

import Mathlib
import Definitions.hex_75.hex_a7.Def_RWPI_SqrtLasso_transportCost
import Definitions.hex_64.hex_14.Def_ModelRiskOT_Duality_extIntegral
import Definitions.hex_4b.hex_4b.Def_WassFSG_Grad_Setting
import Definitions.hex_72.hex_76.Def_WassFSG_Grad_Rademacher
import Theorems.hex_a8.hex_2f.Thm_WassFSG_Lip_lemma_7

open MeasureTheory
namespace WassFSG.Grad

theorem _root_.solution {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    (Ptrue : Measure Z) [IsProbabilityMeasure Ptrue] (n : ℕ) (hn : 0 < n)
    (H : Set (Z → ℝ)) (hcont : ∀ h ∈ H, Continuous h) (hint : ∀ h ∈ H, Integrable h Ptrue) :
    ModelRiskOT.Duality.extIntegral (Measure.pi fun _ : Fin n => Ptrue)
        (fun z => ⨆ h ∈ H, ((∫ x, h x ∂Ptrue - WassFSG.Lip.empMean z h : ℝ) : EReal))
      ≤ 2 * WassFSG.Lip.expectedRad Ptrue n H := by
  first
  | exact (WassFSG.Lip.lemma_7 Ptrue n hn H hcont hint)
  | (intros; exact (WassFSG.Lip.lemma_7 Ptrue n hn H hcont hint))
  | (apply WassFSG.Lip.lemma_7 <;> first | assumption | infer_instance)

end WassFSG.Grad
