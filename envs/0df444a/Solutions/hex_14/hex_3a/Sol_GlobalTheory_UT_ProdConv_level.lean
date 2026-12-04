-- Prove2me | solution 1 for GlobalTheory.UT.ProdConv.level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:43:38.35421+00:00
-- url     : https://prove2.me/submissions/5c4e3ffb-d56d-4136-847e-a2bebd8c6c2e

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_f2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSubSum
import Definitions.hex_82.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SumFCalculus
import Definitions.hex_2e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameRatio
import Definitions.hex_db.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdicSumSectionsOfFiniteSumsOnThickeningsStatement
import Definitions.hex_d1.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ProductOfSectionsExpandsToConvolution
import Theorems.hex_c5.hex_42.Thm_GlobalTheory_UT_ProdConv_prod_mul_coord
import Theorems.hex_12.hex_42.Thm_GlobalTheory_ConvOfProd_exists_sub_sum
import Theorems.hex_9d.hex_cf.Thm_GlobalTheory_ConvOfProd_main
import Theorems.hex_20.hex_36.Thm_GlobalTheory_ConvOfProd_prod_mul_coord
import Theorems.hex_1d.hex_97.Thm_GlobalTheory_ConvOfProd_sum_conv
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_fa.hex_a2.Thm_GlobalTheory_LiftTest_main
import Theorems.hex_ed.hex_eb.Thm_GlobalTheory_sval_eq_zero_of_sum_mul_coord
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d6.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_expandsAt_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.ProdConv
open GlobalTheory.FieldBaseChange
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
namespace GlobalTheory.UT.ProdConv
theorem _root_.solution (e : ℕ) {k l m : ℕ} (r : R) {σ : H0 U.LG.L k} {σ' : H0 U.LG.L l} {σ'' : H0 U.LG.L m} (hm : m = k + l)
    {f : ∀ α, D.toPre.SecB k α} {f' : ∀ α, D.toPre.SecB l α} {f'' : ∀ α, D.toPre.SecB m α}
    (h : U.ExpandsAt e k σ f) (h' : U.ExpandsAt e l σ' f') (h'' : U.ExpandsAt e m σ'' f'')
    (hσ : ∀ (Z : Scheme.{0}) (q : Z ⟶ G.left) (z : Z) (j), q z ∈ U.LG.L.U j →
      sv U m σ'' q z j = constVal (q ≫ G.hom) z r * (sv U k σ q z j * sv U l σ' q z j))
    (p : ∀ α (_ : D.toPre.X), D.toPre.SecB m α) (hp : ∀ α β, IsProd r (f β) (f' (α - β)) (p α β)) (α₀ : D.toPre.X) :
    ∃ S : Finset D.toPre.X, ∀ (Z : Scheme.{0}) (x : Z ⟶ (thickObj R I e D.toPre.P.A).left) (z : Z) (J),
      Good D.toPre.P.L z J → (∀ i ∉ S, sval (p α₀ i) (x ≫ (D.toPre.prBe I e).left) z J = 0) ∧
        sval (f'' α₀) (x ≫ (D.toPre.prBe I e).left) z J =
          ∑ i ∈ S, sval (p α₀ i) (x ≫ (D.toPre.prBe I e).left) z J := by
  classical
  obtain ⟨s, hs⟩ := expandsAt_val U e k σ f h
  obtain ⟨s', hs'⟩ := expandsAt_val U e l σ' f' h'
  obtain ⟨s'', hs''⟩ := expandsAt_val U e m σ'' f'' h''
  have hπ : fGl I G e ≫ G.hom = pGl U e ≫ D.toPre.P.A.hom := (Over.w (fstG I e G)).trans (Over.w (U.gt e).pG).symm
  have key : ∀ (Z : Scheme.{0}) (x : Z ⟶ (thickObj R I e G).left) (z : Z) (J), Good D.toPre.P.L z J →
      ∑ α ∈ s'', sval (f'' α) (x ≫ pGl U e) z J * (val (tG U e α) x z J).val =
        constVal (x ≫ pGl U e ≫ D.toPre.P.A.hom) z r *
        ((∑ α ∈ s, sval (f α) (x ≫ pGl U e) z J * (val (tG U e α) x z J).val) *
          ∑ α ∈ s', sval (f' α) (x ≫ pGl U e) z J * (val (tG U e α) x z J).val) := by
    intro Z x z J hJ
    obtain ⟨j, hj⟩ := exists_chart U.LG.isLB (fGl I G e (x z))
    rw [← (hs Z x z J hJ).2 j hj, ← (hs' Z x z J hJ).2 j hj, ← (hs'' Z x z J hJ).2 j hj,
      hσ Z (x ≫ fGl I G e) z j hj, Category.assoc, hπ, hm, pow_add, Units.val_mul]
    ring
  choose d hd using fun α => ConvOfProd.exists_sub_sum (f'' α) (p α) s
  let S : Finset D.toPre.X := insert α₀ (s'' ∪ Finset.image₂ (· + ·) s s')
  have hd0 := GlobalTheory.sval_eq_zero_of_sum_mul_coord R I D.toPre e G (U.gt e) D.toPre.P.A (𝟙 _) (Fin 4)
    D.toPre.famφB (DegPre.famε m) d S (fun Z x ρ hr z J hJ => by
      obtain rfl : ρ = x ≫ pGl U e := (Category.comp_id ρ).symm.trans hr
      have c := ConvOfProd.sum_conv s s' S (fun β => sval (f β) (x ≫ pGl U e) z J * (val (tG U e β) x z J).val)
        (fun β => sval (f' β) (x ≫ pGl U e) z J * (val (tG U e β) x z J).val)
        (fun v hv => by rw [(hs' Z x z J hJ).1 v hv, zero_mul])
        (fun β hβ v hv => Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image₂_of_mem hβ hv)))
      have c' : ∑ α ∈ s'', sval (f'' α) (x ≫ pGl U e) z J * (val (tG U e α) x z J).val =
          ∑ α ∈ S, sval (f'' α) (x ≫ pGl U e) z J * (val (tG U e α) x z J).val :=
        Finset.sum_subset (fun a ha => Finset.mem_insert_of_mem (Finset.mem_union_left _ ha))
          (fun a _ ha => by rw [(hs'' Z x z J hJ).1 a ha, zero_mul])
      have k₄ := key Z x z J hJ
      rw [← c, c', Finset.mul_sum] at k₄
      rw [← sub_eq_zero.2 k₄, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [hd α Z _ z J hJ, sub_mul, Finset.sum_mul, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun β _ =>
        prod_mul_coord (U.gt e) (add_sub_cancel β α) (hp α β) x z J hJ)) α₀ (Finset.mem_insert_self _ _)
  refine ⟨s, fun Z x z J hJ => ?_⟩
  have hl : ∃ ρ : Z ⟶ Spec (CommRingCat.of (R ⧸ I ^ (e + 1))),
      ρ ≫ thick R I e = (x ≫ (D.toPre.prBe I e).left) ≫ D.toPre.P.A.hom :=
    ⟨x ≫ (thickObj R I e D.toPre.P.A).hom, by
      rw [Category.assoc, Category.assoc, Over.w (D.toPre.prBe I e)]; rfl⟩
  refine ⟨fun β hβ => ?_, ?_⟩
  · refine GlobalTheory.LiftTest.main R I D.toPre e G (U.gt e) D.toPre.P.A (𝟙 _) _ D.toPre.P.L D.toPre.P.isLB _ _ _ (p α₀ β)
      (fun Z x ρ hr z J hJ => ?_) Z _ hl z J hJ
    obtain rfl : ρ = x ≫ pGl U e := (Category.comp_id ρ).symm.trans hr
    have c := prod_mul_coord (U.gt e) (add_sub_cancel β α₀) (hp α₀ β) x z J hJ
    rw [(hs Z x z J hJ).1 β hβ, zero_mul, zero_mul, mul_zero] at c
    exact (Units.mul_left_eq_zero _).1 c
  · have c := GlobalTheory.LiftTest.main R I D.toPre e G (U.gt e) D.toPre.P.A (𝟙 _) _ D.toPre.P.L D.toPre.P.isLB _ _ _ (d α₀)
      hd0 Z _ hl z J hJ
    rw [hd α₀ Z _ z J hJ] at c
    exact sub_eq_zero.1 c
end GlobalTheory.UT.ProdConv
