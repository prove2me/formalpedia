-- Prove2me | solution 1 for GlobalTheory.Published.DeRhamVectorExtension.Family.Filtered.mem_Fil_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:35:37.760959+00:00
-- url     : https://prove2.me/submissions/84553e5a-c4dc-4e76-9efe-9a59101e9361

import Mathlib
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_1d.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DeRhamVectorExtension_93df79d54dfc125a
import Theorems.hex_4b.hex_3f.Thm_GlobalTheory_Published_DeRhamVectorExtension_Family_lie_apply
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
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme)
open GlobalTheory.Cris (dp0)
open GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.DeRhamVectorExtension
variable {p : ℕ} {e : Family p} {R : Type} [CommRing R] (hR : IsNilpotent (p : R))
  {A B : Over (Sp R)} [GrpObj A] [GrpObj B] (hA : IsAbelianScheme A) (hB : IsAbelianScheme B)
  {G H : PDivGroup p R} (t : G.TorsionTower A) (u : H.TorsionTower B)
namespace GlobalTheory.Published.DeRhamVectorExtension
namespace Family.Filtered
theorem _root_.solution (he : e.Filtered) (h : HdR A) :
    h ∈ Fil A ↔ G.lieUnivToLie (e.lie hR hA t h) = 0 := by
  have k := he hR hA t
  rw [Fil, Submodule.mem_dualAnnihilator]
  refine ⟨fun H ↦ LinearMap.ext fun w ↦ ?_, fun H c hc ↦ ?_⟩
  · obtain ⟨c, hc, hw⟩ := k.ge ⟨w, rfl⟩
    exact (congrArg (e.lie hR hA t h) hw.symm).trans ((e.lie_apply hR hA t h c).trans (H c hc))
  · obtain ⟨w, hw⟩ := k.le ⟨c, hc, rfl⟩
    exact (e.lie_apply hR hA t h c).symm.trans
      ((congrArg (e.lie hR hA t h) hw.symm).trans (LinearMap.congr_fun H w))
end Family.Filtered
end GlobalTheory.Published.DeRhamVectorExtension
