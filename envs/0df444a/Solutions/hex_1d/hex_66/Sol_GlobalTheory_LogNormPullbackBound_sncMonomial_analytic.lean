-- Prove2me | solution 1 for GlobalTheory.LogNormPullbackBound.sncMonomial_analytic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T02:28:10.777643+00:00
-- url     : https://prove2.me/submissions/2f437c48-3727-4690-a57f-095fa751de4b

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_33.hex_3d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasure
import Definitions.hex_86.hex_5c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AnalyticSubsetChartLocal
import Definitions.hex_01.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableAbsLogNormSection
import Definitions.hex_86.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackHolomorphic
import Definitions.hex_a8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncPullbackSectionBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
open GlobalTheory GlobalTheory.LogNormPullbackBound
noncomputable section
variable {d n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
namespace GlobalTheory.LogNormPullbackBound
theorem _root_.solution {r : ℕ} (σ : Fin r → Option (Fin n)) (m : Fin r → ℕ) :
    AnalyticOnNhd ℂ (sncMonomial σ m) Set.univ := by
  have : ∀ k ∈ (Finset.univ : Finset (Fin r)), AnalyticOnNhd ℂ (fun z : Fin n → ℂ =>
      (match σ k with
        | some i => z i ^ m k
        | none => 1)) Set.univ := by
    intro k _
    rcases σ k with _ | i
    · exact analyticOnNhd_const
    · intro z _
      exact ((ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt z).pow _
  have h := Finset.analyticOnNhd_prod Finset.univ this
  intro z hz
  refine (h z hz).congr (Filter.Eventually.of_forall fun z' => ?_)
  unfold sncMonomial
  rw [Finset.prod_apply]
  apply Finset.prod_congr rfl
  intro k _
  cases hσ : σ k <;> simp [hσ]
end GlobalTheory.LogNormPullbackBound
