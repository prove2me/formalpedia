-- Prove2me | solution 1 for GlobalTheory.GenericIso.GenericRel.exists_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:58:30.890483+00:00
-- url     : https://prove2.me/submissions/9511dd67-ae3c-4edc-9237-6a2c13b76621

import Mathlib
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyPullbackGeneric
import Definitions.hex_b8.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExpandsGOfGenericRel
import Definitions.hex_40.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenericRel
import Definitions.hex_d2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkDescendsAlongBaseChange
import Definitions.hex_2c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenericIsoOfUniformisationsIsoData
import Theorems.hex_df.hex_3f.Thm_GlobalTheory_GenericIso_exists_square
import Theorems.hex_b0.hex_88.Thm_GlobalTheory_GenericIso_moved_sec_generic
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_f3.hex_0d.Thm_GlobalTheory_FieldBaseChange_expandsF_bijective
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_63.hex_00.Thm_GlobalTheory_ThetaBaseChange_exists_moved
import Theorems.hex_47.hex_a3.Thm_GlobalTheory_ThetaBaseChange_exists_unpull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_ba.hex_e3.Thm_GlobalTheory_expandsG_of_genericRel
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenericIso
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FieldBaseChange GlobalTheory.ThetaBaseChange GlobalTheory.ThetaDescent GlobalTheory.RigidSections
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D D' : DegData R I}
  {A A' : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G G' : Over (Spec (CommRingCat.of R))}
  [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G'] {U : Unif I D A G} {U' : Unif I D' A' G'}
  {hD : IsPullDeg (RingHom.id R) D.toPre D'.toPre} {j : ∀ e : ℕ, thickObj R I e G' ≅ thickObj R I e G}
  {Φ : (Over.pullback (jK R)).obj G' ≅ (Over.pullback (jK R)).obj G}
  {wG : LB.Iso (U'.LG.L.pull (pullback.fst G'.hom (jK R))) (U.LG.L.pull (Φ.hom.left ≫ pullback.fst G.hom (jK R)))}
namespace GlobalTheory.GenericIso
namespace GenericRel
theorem _root_.solution (hGl : GlobalFnsSt) (hR : AdmBase R I) (hG : IsSemiAbelian G) (hG' : IsSemiAbelian G')
    (hj : LevelIso U.toUnifPre U'.toUnifPre hD j) (hw : GenericRel U.toUnifPre U'.toUnifPre hD j Φ wG)
    (ψ : A'.A ≅ A.A) (hψ : Φ.hom ≫ U.gen.hom = U'.gen.hom ≫ ψ.hom)
    {w : LB.Iso (A.L.pull U.gen.hom.left) (U.LG.L.pull (pullback.fst G.hom (jK R)))} (hw₀ : w.IsGen)
    {w' : LB.Iso (A'.L.pull U'.gen.hom.left) (U'.LG.L.pull (pullback.fst G'.hom (jK R)))} (hw' : w'.IsGen) :
    ∃ v : LB.Iso A'.L (A.L.pull ψ.hom.left), PGen v ∧
      ∀ (F : Type) [Field F] [Algebra (FractionRing R) F] (k : ℕ), 1 ≤ k →
        (∀ a' : LB.Sec (LPow A'.A A'.L (k : ℤ) (TFK (R := R) F)), ∃ a : LB.Sec (LPow A.A A.L (k : ℤ) (TFK (R := R) F)),
          Moved v (TFK (R := R) F ◁ ψ.inv).left a' a) ∧
        ∀ a' a b' b, Moved v (TFK (R := R) F ◁ ψ.inv).left a' a → FamRel hD F b'.s b.s →
          U.toUnifPre.ExpandsF F k w a b → U'.toUnifPre.ExpandsF F k w' a' b' := by
  have n₁ : U.gen.inv.left ≫ U.gen.hom.left = 𝟙 _ := by rw [← Over.comp_left, U.gen.inv_hom_id, Over.id_left]
  have n₂ : U'.gen.inv.left ≫ U'.gen.hom.left = 𝟙 _ := by rw [← Over.comp_left, U'.gen.inv_hom_id, Over.id_left]
  have n₃ : U'.gen.hom.left ≫ U'.gen.inv.left = 𝟙 _ := by rw [← Over.comp_left, U'.gen.hom_inv_id, Over.id_left]
  have hP : Φ.hom.left ≫ U.gen.hom.left = U'.gen.hom.left ≫ ψ.hom.left := congrArg (fun q => q.left) hψ
  have hΦ : (U'.gen.hom.left ≫ ψ.hom.left) ≫ U.gen.inv.left = Φ.hom.left := by
    rw [← Over.comp_left, ← Over.comp_left, ← hψ, Category.assoc, U.gen.hom_inv_id, Category.comp_id]
  obtain ⟨v₂, hv₂, hsq⟩ := exists_square A.isLB A'.isLB U.LG.isLB U'.LG.isLB hw₀ n₁ hw' hw.1 hΦ
  obtain ⟨v, hv, hvv⟩ := exists_unpull hv₂ _ n₂ (P := ψ.hom.left) (by rw [← Category.assoc, n₂, Category.id_comp])
  refine ⟨v, hv, fun F _ _ k hk => ⟨fun a' => exists_moved A.isLB A'.isLB ?_ n₂ hv₂ hvv a', ?_⟩⟩
  · exact congrArg (fun q => q.left) (show TFK (R := R) F ◁ ψ.inv ≫ snd _ _ ≫ ψ.hom = snd _ _ by simp)
  · rintro a' a b' b m hb ⟨σ, h₁, h₂⟩
    obtain ⟨-, σ', h₁', -⟩ := ((expandsF_bijective U'.toUnifPre F hGl hk (U'.expand k hk) hw').1 a').exists
    have x₁ : ((TFK (R := R) F ◁ Φ.hom).left ≫ (U.toUnifPre.genF F).left) ≫ (TFK (R := R) F ◁ ψ.inv).left =
        (U'.toUnifPre.genF F).left :=
      congrArg (fun q => q.left) (show (TFK (R := R) F ◁ Φ.hom ≫ U.toUnifPre.genF F) ≫ TFK (R := R) F ◁ ψ.inv =
          U'.toUnifPre.genF F by
        apply CartesianMonoidalCategory.hom_ext <;> simp [reassoc_of% hψ])
    have x₂ : (TFK (R := R) F ◁ Φ.hom).left ≫ (snd (TFK (R := R) F) ((Over.pullback (jK R)).obj G)).left =
        (snd (TFK (R := R) F) ((Over.pullback (jK R)).obj G')).left ≫ Φ.hom.left :=
      congrArg (fun q => q.left) (whiskerLeft_snd (TFK (R := R) F) Φ.hom)
    refine ⟨σ', h₁', expandsG_of_genericRel hGl R I hR D D' A A' G G' hG hG' U U' hD j hj Φ wG hw F k hk σ σ' b b'
      (fun Z r z jL jL' c c' => ?_) hb h₂⟩
    exact moved_sec_generic A.isLB A'.isLB n₃ hP hsq hvv x₁ x₂ m h₁ h₁' Z r z jL jL' c c'
end GenericRel
end GlobalTheory.GenericIso
