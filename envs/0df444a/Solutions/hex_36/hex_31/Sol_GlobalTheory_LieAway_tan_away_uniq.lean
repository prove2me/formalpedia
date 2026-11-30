-- Prove2me | solution 1 for GlobalTheory.LieAway.tan_away_uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:19:10.692636+00:00
-- url     : https://prove2.me/submissions/196ca1dc-afba-482d-8c32-d984378d2ebe

import Mathlib
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_11.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushRProdPtsResP
import Definitions.hex_7f.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTangentIffTanS
import Theorems.hex_d2.hex_e9.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Chart_comp_one__39cc6a6ed057
import Theorems.hex_36.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_cover
import Theorems.hex_36.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_Chart_ofId_ext
import Theorems.hex_a6.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_Chart_res_res
import Theorems.hex_6a.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_Chart_res_scale
import Theorems.hex_66.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Chart_scale_pow_mono
import Theorems.hex_f9.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tanS_away_uniq
import Theorems.hex_3c.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tanS_restrict
import Theorems.hex_3e.hex_b2.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tan_ext_cover
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieAway
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] [∀ s : R, Smooth (Chart.Gs G s).hom]
namespace GlobalTheory.LieAway
theorem _root_.solution (r : R) {w : Chart.sp (R₀ := R) (DualNumber R) ⟶ G} (hw : Chart.TanS w)
    (h1 : Chart.spMap (Chart.dualMapS (Algebra.ofId R (Localization.Away r))) ≫ w = 1) :
    ∃ N : ℕ, Chart.spMap (Chart.scaleS (S := R) (r ^ N)) ≫ w = 1 := by
  classical
  obtain ⟨n, s, hs, hC⟩ := Chart.exists_cover G
  have C : ∀ k, Chart.Chart (Chart.Gs G (s k)) := fun k => (hC k).some
  have hwk : ∀ k, Chart.TanS (Chart.spMap (Chart.dualMapS (Algebra.ofId R (Localization.Away (s k)))) ≫ w) :=
    fun k => Chart.tanS_restrict _ hw
  have hone : ∀ (A : Type) [CommRing A] [Algebra R A], Chart.TanS (1 : Chart.sp (R₀ := R) (DualNumber A) ⟶ G) :=
    fun A _ _ => Chart.comp_one' _
  have h2 : ∀ k, ∃ N : ℕ, Chart.spMap (Chart.scaleS (S := R) (algebraMap R (Localization.Away (s k)) r ^ N)) ≫
      Chart.spMap (Chart.dualMapS (Algebra.ofId R (Localization.Away (s k)))) ≫ w =
      Chart.spMap (Chart.scaleS (S := R) (algebraMap R (Localization.Away (s k)) r ^ N)) ≫ 1 := by
    intro k
    apply Chart.tanS_away_uniq (C k) (A := Localization.Away (s k)) r (hwk k) (hone _)
    have hu : IsUnit (algebraMap R (Localization.Away (algebraMap R (Localization.Away (s k)) r)) r) :=
      Chart.isUnit_qv (s k) r
    rw [Chart.comp_one', Chart.res_res,
      show (IsScalarTower.toAlgHom R (Localization.Away (s k))
          (Localization.Away (algebraMap R (Localization.Away (s k)) r))).comp
          (Algebra.ofId R (Localization.Away (s k))) =
        (Chart.awayHom r _ hu).comp (Algebra.ofId R (Localization.Away r)) from Chart.ofId_ext _ _,
      ← Chart.res_res, h1, Chart.comp_one']
  choose N hN using h2
  refine ⟨Finset.univ.sup N, Chart.tan_ext_cover s hs fun k => ?_⟩
  rw [Chart.comp_one', Chart.res_scale, Algebra.ofId_apply, map_pow,
    Chart.scale_pow_mono _ (Finset.le_sup (f := N) (Finset.mem_univ k)) (hN k), Chart.comp_one']
end GlobalTheory.LieAway
