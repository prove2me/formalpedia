-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_ptsIntegral_congr_d63e9243fe82
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:26:41.231088+00:00
-- url     : https://prove2.me/submissions/9ff3e47d-127a-4e82-87c1-fa40801bcd15

import Mathlib
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_a8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_POmNPolyPencil
import Theorems.hex_f0.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_sheetDensity_congr_07350d1eafe2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.PtsPencil
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.PtsPencil
theorem _root_.solution {e : ℕ} (Q : Ideal (MRing ι)) {φ φ' : Fin e → ((Σ k, ι k) → ℂ) → ℝ}
    (h : ∀ j, ∀ z ∈ mcPts Q, φ j z = φ' j z) (g : ((Σ k, ι k) → ℂ) → ℝ) :
    ptsIntegral Q φ g = ptsIntegral Q φ' g := by
  have hA : ∀ Ψ, ptsIntegralAt Q Ψ φ g = ptsIntegralAt Q Ψ φ' g := fun Ψ => by
    simp only [ptsIntegralAt, sheetDensity_congr Q Ψ h g]
  simp only [ptsIntegral, hA]
end GroundTheory.Heights₂.Heights.LowerBoundFree.PtsPencil
