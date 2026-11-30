-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_mInt_le_of_abs_le_b89e41c36e78
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:36:38.442284+00:00
-- url     : https://prove2.me/submissions/c45361c1-22f6-42a5-bcb9-e7831364d2e1

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_c9.hex_6f.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurveA
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_fe.hex_e2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureA
import Definitions.hex_63.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_GreenMassError
import Definitions.hex_a0.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_SystemIndependence
import Definitions.hex_02.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceRate
import Definitions.hex_b5.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassError
import Theorems.hex_d9.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_abs_mInt_le_0d98d283e74e
import Theorems.hex_cf.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_mInt_zero_c06f5e0ea9e1
import Theorems.hex_14.hex_34.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_mIntegrable_linComb_e34651dc8644
import Theorems.hex_83.hex_47.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_mIntegrable_zero_4bb831af44e3
import Theorems.hex_0e.hex_60.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_abs_mInt_le_5b459bb99dbe
import Theorems.hex_f6.hex_3f.Thm_ReciprocityTheory_AnForm_M_PLC_mInt_zero
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_d4.hex_e7.Thm_ReciprocityTheory_AnForm_M_mIntLinear
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPosPot HoloMap mInt MIntegrable)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassError
variable {e e' : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassError
theorem _root_.solution [CompactSpace X] [T2Space X] (A : FinHolAtlas e X) (V : Set X)
    (Φ : Fin e → LocPot X) (hpot : ∀ i, IsPotential A (Φ i)) (hnn : ∀ i, FormNonneg A V (Φ i))
    (hAn : A.IsAnalyticSubset Vᶜ) (hint : interior Vᶜ = ∅) {g f : X → ℝ}
    (hg : MIntegrable A Φ g) (hf : MIntegrable A Φ f) (K c : ℝ)
    (hle : ∀ x ∈ V, |g x| ≤ c * f x + K) :
    mInt A Φ g ≤ K * mInt A Φ (fun _ => 1) + c * mInt A Φ f := by
  have hK : MIntegrable A Φ (fun _ => K) :=
    ReciprocityTheory.AnForm.M.mIntegrableCont A Φ hpot _ continuous_const
  have h1 : MIntegrable A Φ (fun _ => (1 : ℝ)) :=
    ReciprocityTheory.AnForm.M.mIntegrableCont A Φ hpot _ continuous_const
  have hb := SystemIndependence.mIntegrable_linComb A Φ c hf hK
  have habs := SystemIndependence.abs_mInt_le A V Φ hpot hnn hAn hint hg hb hle
  have l1 := ReciprocityTheory.AnForm.M.mIntLinear A Φ hpot c f (fun _ => K) hf hK
  have l2 := ReciprocityTheory.AnForm.M.mIntLinear A Φ hpot K (fun _ => 1) (fun _ => 0) h1
    (SystemIndependence.mIntegrable_zero A Φ)
  beta_reduce at l1 l2
  rw [SystemIndependence.mInt_zero] at l2
  simp only [mul_one, add_zero] at l2
  rw [l1, l2] at habs
  linarith [le_abs_self (mInt A Φ g)]
end GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassError
