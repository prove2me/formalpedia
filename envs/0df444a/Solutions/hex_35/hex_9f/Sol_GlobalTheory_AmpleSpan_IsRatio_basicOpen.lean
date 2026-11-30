-- Prove2me | solution 1 for GlobalTheory.AmpleSpan.IsRatio.basicOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:49:32.687398+00:00
-- url     : https://prove2.me/submissions/c760d4e3-cfb4-43cd-b657-21df7e18f91c

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Theorems.hex_2c.hex_ff.Thm_GlobalTheory_AmpleSpan_isUnit_gs_iff
import Theorems.hex_13.hex_7b.Thm_GlobalTheory_AmpleSpan_mem_nonzeroLocus_iff_gs
import Theorems.hex_50.hex_4f.Thm_GlobalTheory_AmpleSpan_exists_chart_of_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpleSpan
open ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.DVR
variable {X X' Y Y' Z : Scheme.{0}}
namespace GlobalTheory.AmpleSpan
namespace IsRatio
theorem _root_.solution {H : LB X} {s t : LB.Sec H} {r : Γ(X, nonzeroLocus t)}
    (h : IsRatio s t r) : X.basicOpen r = nonzeroLocus t ⊓ nonzeroLocus s := by
  ext x
  have key : x ∈ nonzeroLocus t → (x ∈ X.basicOpen r ↔ x ∈ nonzeroLocus s) := fun hx => by
    obtain ⟨k, hk⟩ := exists_chart_of_mem t hx
    refine (isUnit_gs_iff (𝟙 X) x _ hx r).symm.trans
      (Iff.trans ?_ (mem_nonzeroLocus_iff_gs s (𝟙 X) x hk).symm)
    rw [h.gs (𝟙 X) x hx hk, IsUnit.mul_iff]
    exact ⟨fun e => ⟨e, (mem_nonzeroLocus_iff_gs t (𝟙 X) x hk).1 hx⟩, fun e => e.1⟩
  exact ⟨fun hx => ⟨X.basicOpen_le _ hx, (key (X.basicOpen_le _ hx)).1 hx⟩,
    fun hx => (key hx.1).2 hx.2⟩
end IsRatio
end GlobalTheory.AmpleSpan
