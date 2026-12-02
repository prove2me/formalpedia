-- Prove2me | solution 1 for UpperTheory.Gal.KunnethLefschetz.G.PX.gvChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:06:59.079146+00:00
-- url     : https://prove2.me/submissions/3288de8a-d8ac-4287-8f99-1f488aa97b79

import Mathlib
import Definitions.hex_dc.hex_32.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FlatSectionExtension_ChartRange
import Definitions.hex_7f.hex_33.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FlatSectionExtension_BlowupChartRelation
import Definitions.hex_f1.hex_a4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FlatSectionExtension_NzdRes
import Definitions.hex_91.hex_69.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FlatSectionExtension_ChartNat
import Definitions.hex_b3.hex_24.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FlatSectionExtension_SectionExt
import Definitions.hex_e8.hex_6e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FlatSectionExtension_GvChart
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_4c.hex_f5.Thm_UpperTheory_Gal_KunnethLefschetz_G_PX_chartNat
import Theorems.hex_9e.hex_4c.Thm_UpperTheory_Gal_KunnethLefschetz_G_PX_gvNzd
import Theorems.hex_68.hex_0c.Thm_UpperTheory_Gal_KunnethLefschetz_G_PX_nzdRes
import Theorems.hex_a3.hex_af.Thm_UpperTheory_Gal_KunnethLefschetz_G_PX_secOf_f
import Theorems.hex_99.hex_46.Thm_UpperTheory_Gal_KunnethLefschetz_G_PX_sectionExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC CrystallineSemistableComparison CrystallineSemistableComparison.Onto UpperTheory.Gal.KunnethLefschetz.G.PX
private theorem appLE_pull {A B C : Scheme.{0}} (f : A ⟶ B) (g : B ⟶ C) (N : C.Opens)
    (h : ⊤ ≤ g ⁻¹ᵁ N) (h' : ⊤ ≤ (f ≫ g) ⁻¹ᵁ N) (a : Γ(C, N)) :
    f.appTop.hom ((g.appLE N ⊤ h).hom a) = ((f ≫ g).appLE N ⊤ h').hom a := by
  have e : g.appLE N ⊤ h ≫ f.appTop = (f ≫ g).appLE N ⊤ h' :=
    by
      have e0 : f.appTop = f.appLE ⊤ ⊤ le_rfl := Scheme.Hom.app_eq_appLE ..
      rw [e0]
      exact Scheme.Hom.appLE_comp_appLE f g N ⊤ ⊤ h le_rfl
  rw [← e]
  rfl
private theorem appLE_congr {A C : Scheme.{0}} {f g : A ⟶ C} (e : f = g) (N : C.Opens)
    (h : ⊤ ≤ f ⁻¹ᵁ N) (h' : ⊤ ≤ g ⁻¹ᵁ N) (a : Γ(C, N)) :
    (f.appLE N ⊤ h).hom a = (g.appLE N ⊤ h').hom a := by
  subst e
  rfl
section
variable {K : Type} [CommRing K] {W Z Y : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of K)} {i : W ⟶ Z}
  {π : Y ⟶ Z} {D : E.LineData Y} {d : ℕ}
private theorem u_pull (B : Blow q i π D d) (α β : B.ι) (k l : Fin d) {V' V : Scheme.{0}}
    (s : V' ⟶ V) (y : V ⟶ Y) (h₁ : ⊤ ≤ y ⁻¹ᵁ (B.c α).C k) (h₂ : ⊤ ≤ y ⁻¹ᵁ (B.c β).C l)
    (h₁' : ⊤ ≤ (s ≫ y) ⁻¹ᵁ (B.c α).C k) (h₂' : ⊤ ≤ (s ≫ y) ⁻¹ᵁ (B.c β).C l) :
    D.u (secOf B α k (s ≫ y) h₁') (secOf B β l (s ≫ y) h₂')
        ((secOf_f B α k (s ≫ y) h₁').trans (secOf_f B β l (s ≫ y) h₂').symm) =
      Units.map s.appTop.hom.toMonoidHom
        (D.u (secOf B α k y h₁) (secOf B β l y h₂)
          ((secOf_f B α k y h₁).trans (secOf_f B β l y h₂).symm)) := by
  have key : ∀ (a b : V' ⟶ D.Y) (ha : a = s ≫ secOf B α k y h₁) (hb : b = s ≫ secOf B β l y h₂)
      (h : a ≫ D.f = b ≫ D.f), D.u a b h = Units.map s.appTop.hom.toMonoidHom
        (D.u (secOf B α k y h₁) (secOf B β l y h₂)
          ((secOf_f B α k y h₁).trans (secOf_f B β l y h₂).symm)) := by
    intro a b ha hb h
    subst ha hb
    exact D.nat s _ _ _
  exact key _ _ (chartNat B α k s y h₁ h₁').2 (chartNat B β l s y h₂ h₂').2 _
private theorem left_pull (B : Blow q i π D d) (α : B.ι) (k : Fin d) {V' V : Scheme.{0}}
    (s : V' ⟶ V) (y : V ⟶ Y) (h₁ : ⊤ ≤ y ⁻¹ᵁ (B.c α).C k)
    (h₁' : ⊤ ≤ (s ≫ y) ⁻¹ᵁ (B.c α).C k) (G : Matrix (Fin d) (Fin d) Γ(V, ⊤)) (m : Fin d) :
    s.appTop.hom (G.mulVec (uV B α k y h₁) m) =
      (G.map s.appTop.hom).mulVec (uV B α k (s ≫ y) h₁') m := by
  rw [RingHom.map_mulVec]
  congr 1
  funext n
  exact ((chartNat B α k s y h₁ h₁').1 n).symm
private theorem right_pull (B : Blow q i π D d) (α β : B.ι) (k l : Fin d) {V' V : Scheme.{0}}
    (s : V' ⟶ V) (y : V ⟶ Y) (h₁ : ⊤ ≤ y ⁻¹ᵁ (B.c α).C k) (h₂ : ⊤ ≤ y ⁻¹ᵁ (B.c β).C l)
    (h₁' : ⊤ ≤ (s ≫ y) ⁻¹ᵁ (B.c α).C k) (h₂' : ⊤ ≤ (s ≫ y) ⁻¹ᵁ (B.c β).C l) (m : Fin d) :
    s.appTop.hom (((((D.u (secOf B α k y h₁) (secOf B β l y h₂)
        ((secOf_f B α k y h₁).trans (secOf_f B β l y h₂).symm))⁻¹ : (Γ(V, ⊤))ˣ) : Γ(V, ⊤)) •
          uV B β l y h₂) m) =
      ((((D.u (secOf B α k (s ≫ y) h₁') (secOf B β l (s ≫ y) h₂')
        ((secOf_f B α k (s ≫ y) h₁').trans (secOf_f B β l (s ≫ y) h₂').symm))⁻¹ : (Γ(V', ⊤))ˣ) : Γ(V', ⊤)) •
          uV B β l (s ≫ y) h₂') m := by
  rw [u_pull B α β k l s y h₁ h₂ h₁' h₂', ← map_inv]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  rw [(chartNat B β l s y h₂ h₂').1 m]
  rfl
end
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC CrystallineSemistableComparison CrystallineSemistableComparison.Onto UpperTheory.Gal.KunnethLefschetz.G.PX
namespace UpperTheory.Gal.KunnethLefschetz.G.PX
theorem _root_.solution :
    ∀ {K : Type} [CommRing K] {W Z Y : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of K)} {i : W ⟶ Z} {π : Y ⟶ Z} {D : E.LineData Y} {d : ℕ} (B : Blow q i π D d) {V : Scheme.{0}} (y : V ⟶ Y) (p : V ⟶ W), y ≫ π = p ≫ i → ∀ (α β : B.ι) (k l : Fin d) (h₁ : ⊤ ≤ y ⁻¹ᵁ (B.c α).C k) (h₂ : ⊤ ≤ y ⁻¹ᵁ (B.c β).C l) (M : Matrix (Fin d) (Fin d) Γ(V, ⊤)), LocMat B α β p M → M.mulVec (uV B α k y h₁) = (((D.u (secOf B α k y h₁) (secOf B β l y h₂) ((secOf_f B α k y h₁).trans (secOf_f B β l y h₂).symm))⁻¹ : (Γ(V, ⊤))ˣ) : Γ(V, ⊤)) • uV B β l y h₂ := by
  intro K _ W Z Y q i π D d B V y p hyp α β k l h₁ h₂ M hL
  funext m
  refine sectionExt _ _ fun x => ?_
  obtain ⟨U, N, hxU, -, n₁, n₂, hU, G, hG, hM⟩ := hL x
  have hxN : π (y x) ∈ N := by
    have h := hU (show (⟨x, hxU⟩ : U) ∈ (⊤ : (U : Scheme.{0}).Opens) from trivial)
    have e : π (y x) = i (p x) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hyp]
    rw [e]
    exact h
  have hyP : y x ∈ (B.c α).C k ⊓ (B.c β).C l ⊓ π ⁻¹ᵁ N :=
    ⟨⟨h₁ (show x ∈ (⊤ : V.Opens) from trivial), h₂ (show x ∈ (⊤ : V.Opens) from trivial)⟩, hxN⟩
  obtain ⟨Q, hQ, hyQ, hQP⟩ := exists_isAffineOpen_mem_and_subset hyP
  have hq1 : ⊤ ≤ Q.ι ⁻¹ᵁ (B.c α).C k := fun z _ => (hQP z.2).1.1
  have hq2 : ⊤ ≤ Q.ι ⁻¹ᵁ (B.c β).C l := fun z _ => (hQP z.2).1.2
  have hqN : ⊤ ≤ (Q.ι ≫ π) ⁻¹ᵁ N := fun z _ => (hQP z.2).2
  have E := gvNzd B Q.ι α β k l hq1 hq2 n₁ n₂ hqN G hG (nzdRes B β l Q hQ hq2)
  let U' : V.Opens := U ⊓ y ⁻¹ᵁ Q
  have hxU' : x ∈ U' := ⟨hxU, hyQ⟩
  have hr : Set.range (U'.ι ≫ y) ⊆ Set.range Q.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact z.2.2
  let s : (U' : Scheme.{0}) ⟶ Q := IsOpenImmersion.lift Q.ι (U'.ι ≫ y) hr
  have hs : s ≫ Q.ι = U'.ι ≫ y := IsOpenImmersion.lift_fac _ _ _
  let r : (U' : Scheme.{0}) ⟶ U := V.homOfLE inf_le_left
  have hr' : r ≫ U.ι = U'.ι := Scheme.homOfLE_ι _ _
  have em : r ≫ U.ι ≫ p ≫ i = s ≫ Q.ι ≫ π := by
    rw [← Category.assoc r, hr', ← Category.assoc s, hs, Category.assoc, hyp]
  have hh : ⊤ ≤ (s ≫ Q.ι ≫ π) ⁻¹ᵁ N := fun z _ => hqN (show s z ∈ (⊤ : (Q : Scheme.{0}).Opens) from trivial)
  have hh' : ⊤ ≤ (r ≫ U.ι ≫ p ≫ i) ⁻¹ᵁ N := em ▸ hh
  have hM' : M.map U'.ι.appTop.hom = (G.map ((Q.ι ≫ π).appLE N ⊤ hqN).hom).map s.appTop.hom := by
    ext a b
    simp only [Matrix.map_apply]
    have e1 := congrFun (congrFun hM a) b
    simp only [Matrix.map_apply] at e1
    have e2 : U'.ι.appTop.hom (M a b) = r.appTop.hom (U.ι.appTop.hom (M a b)) := by
      rw [← hr']
      rfl
    rw [e2, e1, appLE_pull r _ N hU hh', appLE_pull s _ N hqN hh]
    exact appLE_congr em N _ _ _
  have hs1 : ⊤ ≤ (s ≫ Q.ι) ⁻¹ᵁ (B.c α).C k := fun z _ => hq1 (show s z ∈ (⊤ : (Q : Scheme.{0}).Opens) from trivial)
  have hs2 : ⊤ ≤ (s ≫ Q.ι) ⁻¹ᵁ (B.c β).C l := fun z _ => hq2 (show s z ∈ (⊤ : (Q : Scheme.{0}).Opens) from trivial)
  have E1 := congrArg s.appTop.hom (congrFun E m)
  rw [left_pull B α k s Q.ι hq1 hs1 _ m, right_pull B α β k l s Q.ι hq1 hq2 hs1 hs2 m] at E1
  have key : ∀ (y₂ : (U' : Scheme.{0}) ⟶ Y) (_ : s ≫ Q.ι = y₂) (a₁ : ⊤ ≤ y₂ ⁻¹ᵁ (B.c α).C k)
      (a₂ : ⊤ ≤ y₂ ⁻¹ᵁ (B.c β).C l),
      ((G.map ((Q.ι ≫ π).appLE N ⊤ hqN).hom).map s.appTop.hom).mulVec (uV B α k y₂ a₁) m =
        ((((D.u (secOf B α k y₂ a₁) (secOf B β l y₂ a₂)
          ((secOf_f B α k y₂ a₁).trans (secOf_f B β l y₂ a₂).symm))⁻¹ : (Γ((U' : Scheme.{0}), ⊤))ˣ) :
            Γ((U' : Scheme.{0}), ⊤)) • uV B β l y₂ a₂) m := by
    intro y₂ e a₁ a₂
    subst e
    exact E1
  have h₁' : ⊤ ≤ (U'.ι ≫ y) ⁻¹ᵁ (B.c α).C k := fun z _ => h₁ (show z.1 ∈ (⊤ : V.Opens) from trivial)
  have h₂' : ⊤ ≤ (U'.ι ≫ y) ⁻¹ᵁ (B.c β).C l := fun z _ => h₂ (show z.1 ∈ (⊤ : V.Opens) from trivial)
  refine ⟨U', hxU', ?_⟩
  rw [left_pull B α k U'.ι y h₁ h₁' M m, right_pull B α β k l U'.ι y h₁ h₂ h₁' h₂' m, hM']
  exact key _ hs _ _
end UpperTheory.Gal.KunnethLefschetz.G.PX
