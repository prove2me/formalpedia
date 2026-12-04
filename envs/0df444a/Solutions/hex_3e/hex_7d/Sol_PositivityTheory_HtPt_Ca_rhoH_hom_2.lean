-- Prove2me | solution 2 for PositivityTheory.HtPt.Ca.rhoH_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:32:39.345498+00:00
-- url     : https://prove2.me/submissions/3be7ed12-fa13-4d3c-9003-c5497b209f86

import Definitions.hex_10.hex_27.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1IdentityLeft
import Definitions.hex_af.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CanonA
import Definitions.hex_e9.hex_d0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_BilinearPartAx3
import Theorems.hex_58.hex_a5.Thm_PositivityTheory_HtPt_Ca_bil_sy_skew
import Theorems.hex_7c.hex_83.Thm_PositivityTheory_HtPt_Ca_rhoH_mul
import Theorems.hex_18.hex_62.Thm_PositivityTheory_HtPt_Ca_rhoH_add
import Theorems.hex_dd.hex_fa.Thm_PositivityTheory_HtPt_Ca_pairH_adj
import Theorems.hex_c3.hex_4c.Thm_PositivityTheory_HtPt_Ca_Z_pt
import Theorems.hex_ae.hex_71.Thm_PositivityTheory_HtPt_Ca_lin_comp
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ca
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
variable {R : Type} [CommRing R] {d : ℕ}
variable {O : Type} [CommRing O] [StarRing O]
namespace PositivityTheory.HtPt.Ca
theorem _root_.solution : ∀ (R : Type) [CommRing R] (d : ℕ) (O : Type) [CommRing O] [StarRing O] (B : FB R d O), (∃ ρH : O →+* Module.End R ((Fin d → R) × (Fin d → R)), ∀ a, ρH a = rhoH B a) ∧ (bil B.sy 1 1).transpose = - bil B.sy 1 1 ∧ ∀ a y y', pairH B (rhoH B a y) y' = pairH B y (rhoH B (star a) y') := by
  intro R _ d O _ _ B
  have r1 : rho B 1 = 1 := by
    show lin (B.A.act 1) 1 = 1
    rw [B.A.one_act]
    exact (lin_comp R d (pt R d 0) (pt R d 0) (Z_pt 0) (Z_pt 0)).2.1
  have b1 : bil (B.ad 1) 1 1 = 0 := by
    rw [B.ad_one]
    ext i j
    simp [bil, coeff_one]
  have one : rhoH B 1 = 1 := by
    apply LinearMap.ext
    rintro ⟨u, v⟩
    simp [rhoH, r1, b1]
  have zero : rhoH B 0 = 0 := by
    have h := rhoH_add B 0 0
    simpa using h
  let f : O →+* Module.End R ((Fin d → R) × (Fin d → R)) :=
    { toFun := rhoH B, map_one' := one, map_mul' := fun a b => rhoH_mul B a b,
      map_zero' := zero, map_add' := fun a b => rhoH_add B a b }
  exact ⟨⟨f, fun a => rfl⟩, bil_sy_skew B, fun a y y' => pairH_adj B a y y'⟩
end PositivityTheory.HtPt.Ca
