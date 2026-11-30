-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.InterpolationPeaks.peak_of_interpGt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:07:25.176907+00:00
-- url     : https://prove2.me/submissions/e472d5c6-527e-4062-a6a4-7297a25e2aca

import Mathlib
import Definitions.hex_b0.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_BasePsiLeviLowerBound
import Definitions.hex_de.hex_ee.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_InterpolationPeaks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.InterpolationPeaks
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
open MeasureTheory Topology
open scoped ContDiff ENNReal
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (E)
variable {E}
namespace GlobalTheory.IndefiniteRowSideFullHecke.InterpolationPeaks
theorem _root_.solution (h : InterpGtStatement E) (X : Data E r) (Xa : ArchInM X) (Fl : FlatM X Xa)
    (hd : PropDisc X) (hm : ModeBound X)
    (hq : HasMargin X Xa.Fp Xa.L (fun x => tFac Xa * Xa.ps0 x) (bExp X)) (j : Fin Fl.δ) :
    ∃ P ∈ X.SSgt Xa.Fp Xa.c1, ∀ j', P (Fl.xs j') ≠ 0 ↔ j' = j := by
  obtain ⟨P, hP, hv⟩ := h r X Xa Fl hd hm hq (fun j' => if j' = j then 1 else 0)
  refine ⟨P, hP, fun j' => ?_⟩
  rw [hv]; by_cases e : j' = j <;> simp [e]
end GlobalTheory.IndefiniteRowSideFullHecke.InterpolationPeaks
