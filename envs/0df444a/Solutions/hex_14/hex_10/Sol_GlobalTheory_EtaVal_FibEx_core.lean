-- Prove2me | solution 1 for GlobalTheory.EtaVal.FibEx.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:44:07.512613+00:00
-- url     : https://prove2.me/submissions/78bdf3ca-c674-46cd-b100-e4f4e6760a34

import Mathlib
import Definitions.hex_7b.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_ExistsSecTie
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_9a.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_DataAtPointN3
import Definitions.hex_0d.hex_b6.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiesOverBaseChange
import Definitions.hex_5d.hex_73.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETPoint
import Definitions.hex_d1.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThetaFramePf
import Definitions.hex_ad.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenMove
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_8a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsFibIntTh
import Theorems.hex_96.hex_4f.Thm_GlobalTheory_EtaVal_FibEx_exists_along
import Theorems.hex_80.hex_a4.Thm_GlobalTheory_EtaVal_FibEx_val_of_pmaps
import Theorems.hex_16.hex_01.Thm_GlobalTheory_EtaVal_FibEx_exists_sec_one
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_15.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pgen_cancel
import Theorems.hex_a0.hex_53.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pmaps_comp
import Theorems.hex_79.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_cancel
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_0b.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_gen_move
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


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
open GlobalTheory GlobalTheory.EtaVal
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj GlobalTheory.EtaForm GlobalTheory.EtaVal
open Formalism.MainNotions.DIV.Cons (SCF intO)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.EtaVal.FibEx
namespace GlobalTheory.EtaVal.FibEx
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
    {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
    (U : UnifPre I D A G) (PP : RigLB G) (hPP : U.LG = PP)
    {T : Over (Spec (CommRingCat.of (FractionRing R)))} [GrpObj T] [IsCommMonObj T] (L' : RigLB T)
    {φ : T.left ⟶ G.left} (cart : IsGrpPullback T G (jK R) φ) (w : LB.Iso L'.L (PP.L.pull φ)) (hw : PGen w)
    (hr : PMaps w (K := PUnit) (fun _ => eSec T) (fun _ => eSec G) (fun _ => 1) L'.rig PP.rig (jK R))
    (θ : LB.Sec PP.L) (σ : LB.Sec L'.L)
    (hθ : ∀ (Z : Scheme.{0}) (r : Z ⟶ T.left) (z : Z) j k, φ (r z) ∈ PP.L.U j → r z ∈ L'.L.U k →
      gs (r ≫ φ) z _ (θ.f j) = (Geo.Tor.gw w r z j k).val * gs r z _ (σ.f k)) :
    ∃ (κ : A.A ≅ T) (_ : IsMonHom κ.hom) (_ : κ.hom.left ≫ φ = U.gen.inv.left ≫ pullback.fst G.hom (jK R))
      (w' : LB.Iso A.L (L'.L.pull κ.hom.left)) (ρ : LB.Gen (A.L.pull (eSec A.A))) (w₀ : GlobalTheory.UT.W0 U), PGen w' ∧
      PMaps w' (K := PUnit) (fun _ => eSec A.A) (fun _ => eSec T) (fun _ => 1) ρ L'.rig (𝟙 _) ∧
      GlobalTheory.UT.NormW U w₀ ρ ∧
      ∀ (F : Type) [Field F] [Algebra (FractionRing R) F] (th : GlobalTheory.UT.SecA A F 1),
        (∀ (Z : Scheme.{0}) (r : Z ⟶ (TFK (R := R) F ⊗ A.A).left) (z : Z) (JA) (i : L'.L.ι), Good A.L z JA →
          κ.hom.left ((r ≫ (snd (TFK (R := R) F) A.A).left) z) ∈ L'.L.U i →
          gs ((r ≫ (snd (TFK (R := R) F) A.A).left) ≫ κ.hom.left) z _ (σ.f i) =
            (Geo.Tor.gw w' (r ≫ (snd (TFK (R := R) F) A.A).left) z i
              (JA (r ≫ (snd (TFK (R := R) F) A.A).left))).val * GlobalTheory.UT.sA th r z JA) → IntTh U w₀ th := by
  subst hPP
  have := U.gen_hom
  have hi : IsMonHom U.gen.symm.hom := inferInstanceAs (IsMonHom U.gen.inv)
  have hA : IsGrpPullback A.A G (jK R) (U.gen.inv.left ≫ pullback.fst G.hom (jK R)) :=
    ((isGrpPullback_of_iso U.gen.symm).comp (isGrpPullback_pullback G (jK R))).congr (Category.id_comp _) rfl
  obtain ⟨κ, hκ, eκ⟩ := grpPullback_iso hA cart
  obtain ⟨w₀, g₀⟩ := U.ext
  have ug : U.gen.inv.left ≫ U.gen.hom.left = 𝟙 _ := by rw [← Over.comp_left, U.gen.inv_hom_id, Over.id_left]
  have gu : U.gen.hom.left ≫ U.gen.inv.left = 𝟙 _ := by rw [← Over.comp_left, U.gen.hom_inv_id, Over.id_left]
  obtain ⟨v, gv', hv⟩ := exists_along ug w₀ ((isGen_iff w₀).1 g₀) eκ.symm
  obtain ⟨w', Tr⟩ := exists_cancel U.LG.isLB w v hw gv' L'.isLB A.isLB
  have g' := Tr.pgen_cancel U.LG.isLB hw gv'
  have e₁ : eSec A.A ≫ κ.hom.left = 𝟙 _ ≫ eSec T := (cubeMapOf (isGrpPullback_of_iso κ)).e_comm
  have e₂ : eSec A.A ≫ U.gen.inv.left = 𝟙 _ ≫ eSec ((Over.pullback (jK R)).obj G) :=
    (cubeMapOf (isGrpPullback_of_iso U.gen.symm)).e_comm
  have e₃ : eSec A.A ≫ κ.hom.left ≫ φ = (𝟙 _ ≫ jK R) ≫ eSec G := by
    rw [eκ, Category.id_comp]; exact (cubeMapOf hA).e_comm
  obtain ⟨ρ, gρ, hρ⟩ := H1.exists_gen_move L'.isLB A.isLB w' g' (K := PUnit) (fun _ => eSec T) (fun _ => eSec A.A)
    (fun _ => 1) (𝟙 _) (fun _ => e₁) L'.rig L'.rigGen
  refine ⟨κ, hκ, eκ, w', ρ, w₀, g', hρ, ⟨g₀, gρ, fun z JA JG hA' hG => ?_⟩, fun F _ _ th H => ?_⟩
  · have k := val_of_pmaps e₃ (Tr.pmaps_comp L'.isLB (fun _ => e₁) hr hρ) z hA' hG
    rw [hv _ _ z _ _ ((congrArg (fun q => q z ∈ U.LG.L.U (JG _)) e₃).mpr (hG _)) (hA' _), e₂,
      Category.id_comp, Category.id_comp] at k
    exact k
  · obtain ⟨σ₁, h₁⟩ := exists_sec_one θ
    refine ⟨g₀, σ₁, fun Z r z JA JG hA' hG => ?_⟩
    rw [h₁ _ _ z JG hG]
    have q₁ : (U.genF F).left ≫ (snd (TFK (R := R) F) A.A).left =
        (snd (TFK (R := R) F) ((Over.pullback (jK R)).obj G)).left ≫ U.gen.hom.left :=
      congrArg (fun q => q.left) (lift_snd (fst _ _) (snd (TFK (R := R) F) ((Over.pullback (jK R)).obj G) ≫ U.gen.hom))
    have H' := fun i => H Z (r ≫ (U.genF F).left) z JA i hA'
    have q₂ : ((r ≫ (U.genF F).left) ≫ (snd (TFK (R := R) F) A.A).left) ≫ U.gen.inv.left =
        r ≫ (snd (TFK (R := R) F) ((Over.pullback (jK R)).obj G)).left := by
      rw [Category.assoc r, q₁, Category.assoc, Category.assoc, gu, Category.comp_id]
    have q₃ : r ≫ (snd (TFK (R := R) F) ((Over.pullback (jK R)).obj G)).left ≫ pullback.fst G.hom (jK R) =
        (((r ≫ (U.genF F).left) ≫ (snd (TFK (R := R) F) A.A).left) ≫ κ.hom.left) ≫ φ := by
      rw [Category.assoc _ κ.hom.left, eκ, ← Category.assoc _ U.gen.inv.left, q₂, Category.assoc]
    rw [q₃, ← q₂]
    generalize (r ≫ (U.genF F).left) ≫ (snd (TFK (R := R) F) A.A).left = a at H' ⊢
    obtain ⟨i, hi'⟩ := exists_chart L'.isLB (κ.hom.left (a z))
    have hj : φ (κ.hom.left (a z)) ∈ U.LG.L.U (JG (((a ≫ κ.hom.left) ≫ φ) ≫ 𝟙 _)) := hG (((a ≫ κ.hom.left) ≫ φ) ≫ 𝟙 _)
    rw [hθ Z (a ≫ κ.hom.left) z _ i hj hi', H' i hi', ← hv Z a z _ _ hj (hA' a), Tr Z a z _ i _ hj hi' (hA' a),
      Units.val_mul, _root_.mul_assoc]
end GlobalTheory.EtaVal.FibEx
