-- Prove2me | solution 1 for GlobalTheory.RegToResolution.measurableSet_inter_preimage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:36:06.318178+00:00
-- url     : https://prove2.me/submissions/18315d56-4cc9-4f5e-b9e8-f2160017d08e

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_df.hex_79.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Degree
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_7a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableSetInterPreimage

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RegToResolution
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt GlobalTheory.TruncCoord
open scoped ENNReal
noncomputable section
namespace GlobalTheory.RegToResolution
theorem _root_.solution {m : ℕ} {U : Set (Fin m → ℂ)} (hU : IsOpen U)
    {g : (Fin m → ℂ) → (Fin m → ℂ)} (hg : ContinuousOn g U) {s : Set (Fin m → ℂ)}
    (hs : MeasurableSet s) : MeasurableSet (U ∩ g ⁻¹' s) := by
  classical
  have hm : Measurable (U.piecewise g fun _ => 0) :=
    hg.measurable_piecewise continuousOn_const hU.measurableSet
  have : U ∩ g ⁻¹' s = U ∩ (U.piecewise g fun _ => 0) ⁻¹' s := by
    ext w
    constructor
    · rintro ⟨hw, hs⟩
      exact ⟨hw, by simpa [Set.piecewise_eq_of_mem _ _ _ hw] using hs⟩
    · rintro ⟨hw, hs⟩
      exact ⟨hw, by simpa [Set.piecewise_eq_of_mem _ _ _ hw] using hs⟩
  rw [this]
  exact hU.measurableSet.inter (hm hs)
end GlobalTheory.RegToResolution
