-- Prove2me | solution 1 for GlobalTheory.BoxFamily.box_fe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:15:10.680997+00:00
-- url     : https://prove2.me/submissions/c1bb5e42-e694-4e5b-97ab-978f0b3000f4

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Theorems.hex_fe.hex_7c.Thm_GlobalTheory_BoxFamily_boxPull_val
import Theorems.hex_9a.hex_49.Thm_GlobalTheory_BoxFamily_exists_good_at
import Theorems.hex_e6.hex_dd.Thm_GlobalTheory_BoxFamily_trF_pr
import Theorems.hex_f0.hex_75.Thm_GlobalTheory_BoxFamily_xe_shift
import Theorems.hex_ad.hex_10.Thm_GlobalTheory_BoxFamily_unit_shuffle
import Theorems.hex_60.hex_fa.Thm_GlobalTheory_BoxFamily_gen_box
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_94.hex_d3.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gen_fe
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BoxFamily
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D' D : DegPre R} (pD : IsPowDeg D' D j)
  (F : Type) [Field F] [Algebra (FractionRing R) F]
namespace GlobalTheory.BoxFamily
theorem _root_.solution (hG : GlobalFnsSt) (k : ℕ) (Fs : Fin j → Fam D F k)
    (s' : ∀ α' : D'.X, LB.Sec (LB.LinComb D'.P.L (DegPre.famφ D' F α') (DegPre.famε k)))
    (hs : ∀ α', IsBoxPull pD.w (prB pD F) (famφ_pr pD F α') (s' α') (fun i => (Fs i).s (pD.xe α' i))) :
    DegPre.FamFE D' F k s' := by
  intro mu α u' hu' hc'
  choose u hu hc using fun i => (gen_fe (D := D) (F := F) hG k (pD.xe mu i) (pD.xe α i)).1
  refine (secRel_iff D'.P.isLB _ _ _ _ _ _ _ _ _ u').2 fun y J' hJ' => ?_
  obtain ⟨J, hJ⟩ := exists_good_at D.P.isLB y
  have e₁ := boxPull_val (hs (α + k • mu)) (𝟙 _) y hJ hJ'
  have e₂ := boxPull_val (hs α) (𝟙 _ ≫ (DegPre.trF D' F mu).left) y hJ hJ'
  have e₃ := gen_box pD F hG k α mu u' hu' hc' u hu hc (𝟙 _) y hJ hJ'
  have e₄ : ∀ i, sval ((Fs i).s (pD.xe (α + k • mu) i)) (𝟙 _ ≫ prB pD F i) y J =
      sval ((Fs i).s (pD.xe α i)) ((𝟙 _ ≫ (DegPre.trF D' F mu).left) ≫ prB pD F i) y J *
        (val (u i) (𝟙 _ ≫ prB pD F i) y J).val := fun i => by
    have := (secRel_iff D.P.isLB _ _ _ _ _ _ _ _ _ (u i)).1 ((Fs i).fe _ _ (u i) (hu i) (hc i)) _
      (𝟙 _ ≫ prB pD F i) y J hJ
    rw [xe_shift, this, Category.assoc, Category.assoc, trF_pr]
  have e₅ : (∏ a, om pD.w y J J' (𝟙 _ ≫ DegPre.deltaφ D' F k α mu a) ^ DegPre.deltaε k a) =
      (∏ a, om pD.w y J J' (𝟙 _ ≫ DegPre.famφ D' F (α + k • mu) a) ^ DegPre.famε k a) *
      (∏ a, om pD.w y J J' ((𝟙 _ ≫ (DegPre.trF D' F mu).left) ≫ DegPre.famφ D' F α a) ^ DegPre.famε k a)⁻¹ := by
    simp only [Category.assoc]
    exact prod_sum₂ (K := Fin 4) (K' := Fin 4) _ rfl (prod_neg _ _ rfl)
  refine (∏ a, om pD.w y J J' (𝟙 _ ≫ DegPre.famφ D' F (α + k • mu) a) ^ DegPre.famε k a).mul_right_inj.1 ?_
  refine e₁.trans ((Finset.prod_congr rfl fun i _ => e₄ i).trans ?_)
  rw [Finset.prod_mul_distrib, ← Units.coe_prod, ← e₃, e₅]
  refine (congrArg₂ (· * ·) e₂.symm rfl).trans ?_
  exact unit_shuffle _ _ _ _
end GlobalTheory.BoxFamily
