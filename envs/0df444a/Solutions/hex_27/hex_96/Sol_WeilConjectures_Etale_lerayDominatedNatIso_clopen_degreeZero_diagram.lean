-- Prove2me | solution 1 for WeilConjectures.Etale.lerayDominatedNatIso_clopen_degreeZero_diagram
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:51:46.542771+00:00
-- url     : https://prove2.me/submissions/457615ae-1f97-4827-abe4-f37197a9fcb0

import Mathlib
import Definitions.hex_ac.hex_ef.Def_WeilConjectures_Etale_LerayDominatedNatIsoClopenDegreeZeroDiagramDefs
import Theorems.hex_02.hex_e2.Thm_WeilConjectures_Etale_concentratedRead_diagram
import Theorems.hex_8b.hex_c0.Thm_WeilConjectures_Etale_lerayDominatedNatIso_eq_through
import Theorems.hex_b0.hex_2b.Thm_WeilConjectures_Etale_lerayThroughOpenIso_degreeZero_diagram
import Theorems.hex_a5.hex_89.Thm_WeilConjectures_Etale_shriekPushId_single
import Theorems.hex_a7.hex_1b.Thm_WeilConjectures_Etale_sq10Exchange_clopen_trivial
import Theorems.hex_38.hex_2f.Thm_WeilConjectures_Etale_cde_omega

attribute [local instance] WeilConjectures.Etale.gdeShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayDominatedNatIso_clopen_degreeZero_diagram`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem cde_hd {𝒟 𝒜 ℬ : Type*} [Category* 𝒟] [Category* 𝒜] [Category* ℬ] {E : 𝒟 ⥤ 𝒜}
    {F F' : 𝒜 ⥤ ℬ} {G : 𝒜 ⥤ 𝒜} (L : 𝒜 ⥤ ℬ) (h : E ⋙ F = E ⋙ F') (T : E ⋙ F' ≅ E ⋙ (G ⋙ L))
    (σ : G ≅ 𝟭 𝒜) (ν : 𝒟) :
    (eqToIso h ≪≫ T ≪≫ Functor.isoWhiskerLeft E (Functor.isoWhiskerRight σ L ≪≫ Functor.leftUnitor L)).hom.app ν =
      eqToHom (by rw [h]) ≫ T.hom.app ν ≫ L.map (σ.hom.app (E.obj ν)) := by
  simp [eqToHom_app]

private theorem cde_ki {𝒜 𝒞 ℬ ℰ : Type*} [Category* 𝒜] [Category* 𝒞] [Category* ℬ] [Category* ℰ]
    {J : 𝒜 ⥤ 𝒞} {S : ℬ ⥤ 𝒞} {J! : ℰ ⥤ ℬ}
    {A₀ A₁ A₂ A₃ A₄ : 𝒜} {E₀ E₁ E₂ : ℰ} {B₀ B₁ B₃ : ℬ}
    {spi : A₀ ⟶ A₄} {a : A₀ ⟶ A₁} {b : A₁ ⟶ A₂} {c : A₂ ⟶ A₃} {d : A₃ ⟶ A₄}
    {conc : J.obj A₀ ⟶ S.obj B₀} {e1 : B₀ ⟶ B₁} {e2 : B₁ ⟶ J!.obj E₀} {θ : J!.obj E₀ ⟶ B₃}
    {h : E₀ ⟶ E₁} {ψ0 : E₁ ⟶ E₂} {g : J!.obj E₂ ⟶ B₃} {hinv : E₁ ⟶ E₀}
    {ε' : J.obj A₃ ⟶ S.obj (J!.obj E₁)} {εΛ : J.obj A₄ ⟶ S.obj (J!.obj E₂)}
    (hcdi : spi = a ≫ b ≫ c ≫ d) (hcds : θ = J!.map (h ≫ ψ0) ≫ g) (hi : hinv ≫ h = 𝟙 _)
    (hcr : conc ≫ S.map (e1 ≫ e2) = J.map (a ≫ b ≫ c) ≫ ε' ≫ S.map (J!.map hinv))
    (hnat : J.map d ≫ εΛ = ε' ≫ S.map (J!.map ψ0)) :
    J.map spi ≫ εΛ ≫ S.map g = conc ≫ S.map (e1 ≫ e2 ≫ θ) := by
  subst hcdi hcds
  have hS : S.map (J!.map hinv) ≫ S.map (J!.map h) = 𝟙 _ := by
    rw [← S.map_comp, ← J!.map_comp, hi, J!.map_id, S.map_id]
  simp only [Functor.map_comp, Category.assoc] at hcr hnat ⊢
  rw [reassoc_of% hcr, reassoc_of% hnat, reassoc_of% hS]

private theorem cde_transport {X Y S : Scheme.{0}} {i i' : X ⟶ Y} [IsOpenImmersion i] [IsOpenImmersion i']
    (h : i = i') (q : Y ⟶ S) [IsFinite q] (Λ : SmallEtaleAbelianSheaf X) :
    eqToHom (by subst h; rfl : (derivedPush q).obj ((pullPlus (shriek i)).obj ((Sp _ 0).obj Λ)) =
        (derivedPush q).obj ((pullPlus (shriek i')).obj ((Sp _ 0).obj Λ))) ≫
        (derivedPush q).map ((exactPlusSingleNatIso (shriek i') 0).hom.app Λ) ≫
        (rightDerivedExactNatIso (smallEtalePushforward q)).hom.app ((Sp _ 0).obj ((shriek i').obj Λ)) ≫
        (exactPlusSingleNatIso (smallEtalePushforward q) 0).hom.app ((shriek i').obj Λ) ≫
        (Sp _ 0).map ((smallEtalePushforward q).map
          (eqToHom (by subst h; rfl : (shriek i').obj Λ = (shriek i).obj Λ))) =
      (derivedPush q).map ((exactPlusSingleNatIso (shriek i) 0).hom.app Λ) ≫
        (rightDerivedExactNatIso (smallEtalePushforward q)).hom.app ((Sp _ 0).obj ((shriek i).obj Λ)) ≫
        (exactPlusSingleNatIso (smallEtalePushforward q) 0).hom.app ((shriek i).obj Λ) := by
  subst h
  simp

private theorem cde_eqobj {X Y : Scheme.{0}} {i i' : X ⟶ Y} [IsOpenImmersion i] [IsOpenImmersion i']
    (h : i = i') (Λ : SmallEtaleAbelianSheaf X) : (shriek i).obj Λ = (shriek i').obj Λ := by
  subst h; rfl

private theorem cde_sheaf {ℰ ℬ ℱ 𝒟 : Type*} [Category* ℰ] [Category* ℬ] [Category* ℱ] [Category* 𝒟]
    {Pjp : ℰ ⥤ ℱ} {Pp : ℬ ⥤ ℱ} {Pj : ℰ ⥤ ℬ} (S : ℱ ⥤ 𝒟) {C : Pj ⋙ Pp ≅ Pjp} {Λ F' L1 : ℰ} {Jl : ℬ}
    {eT : F' ⟶ L1} {s : L1 ⟶ Λ} {ω : Λ ⟶ F'} {ci : Pj.obj Λ ⟶ Jl} {ch : Jl ⟶ Pj.obj Λ}
    (hci : ci ≫ ch = 𝟙 _) (hω : eT ≫ s ≫ ω = 𝟙 _) :
    S.map (Pjp.map eT) ≫ S.map (Pjp.map s ≫ C.inv.app Λ ≫ Pp.map ci) ≫ S.map (Pp.map (ch ≫ Pj.map ω)) =
      S.map (C.inv.app F') := by
  have n := C.inv.naturality ω
  simp only [Functor.comp_map] at n
  simp only [← S.map_comp]
  congr 1
  rw [Pp.map_comp]
  simp only [Category.assoc]
  rw [← Pp.map_comp_assoc, hci, Pp.map_id, Category.id_comp, ← n, ← Pjp.map_comp_assoc,
    ← Pjp.map_comp_assoc, Category.assoc, hω, Pjp.map_id, Category.id_comp]

private theorem cde_main {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] {R : 𝒞 ⥤ 𝒟}
    {Z₀ Z₁ Z₅ Z₆ Z₈ Z₉ Z₁₀ Z₁₁ Z₁₂ Z₁₃ Z₁₄ Z₁₅ : 𝒟} {W₂ W₃ W₄ W₇ : 𝒞}
    {Dom : Z₀ ⟶ R.obj W₃} {t0 : Z₀ ⟶ Z₁} {TO : Z₁ ⟶ R.obj W₂} {spiJ : W₂ ⟶ W₃} {εΛ : W₃ ⟶ W₄}
    {Sg : W₄ ⟶ W₇} {M : W₂ ⟶ W₇} {v1 : R.obj W₇ ⟶ Z₈} {v2 : Z₈ ⟶ Z₉} {u1 : R.obj W₄ ⟶ Z₅} {u2 : Z₅ ⟶ Z₆}
    {Pg : Z₅ ⟶ Z₈} {Sg' : Z₆ ⟶ Z₉} {s1 : Z₁ ⟶ Z₁₀} {s2 : Z₁₀ ⟶ Z₁₁} {s3 : Z₁₁ ⟶ Z₁₂} {sC : Z₁₂ ⟶ Z₉}
    {Se : Z₁₂ ⟶ Z₁₅} {r1 : Z₀ ⟶ Z₁₃} {r2 : Z₁₃ ⟶ Z₁₄} {r3 : Z₁₄ ⟶ Z₁₅} {Sψ : Z₁₅ ⟶ Z₆}
    (hd : Dom = t0 ≫ TO ≫ R.map spiJ) (hKI : spiJ ≫ εΛ ≫ Sg = M)
    (hF1 : TO ≫ R.map M ≫ v1 ≫ v2 = s1 ≫ s2 ≫ s3 ≫ sC)
    (n1 : R.map Sg ≫ v1 = u1 ≫ Pg) (n2 : Pg ≫ v2 = u2 ≫ Sg')
    (hF4 : t0 ≫ s1 ≫ s2 ≫ s3 ≫ Se = r1 ≫ r2 ≫ r3) (hF5 : Se ≫ Sψ ≫ Sg' = sC) (hm : Mono Sg') :
    Dom ≫ R.map εΛ ≫ u1 ≫ u2 = r1 ≫ r2 ≫ r3 ≫ Sψ := by
  rw [← cancel_mono Sg']
  subst hd hKI
  have hR : R.map spiJ ≫ R.map εΛ ≫ R.map Sg = R.map (spiJ ≫ εΛ ≫ Sg) := by
    rw [R.map_comp, R.map_comp]
  simp only [Category.assoc]
  rw [← n2, ← reassoc_of% n1, reassoc_of% hR, hF1, ← reassoc_of% hF4, hF5]

set_option backward.isDefEq.respectTransparency.types false in

/-- The dominated comparison along a clopen section in degree zero -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X P S : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] [IsClosedImmersion j] (hj : LocallyProjective K j)
    (p : P ⟶ S) [IsFinite p] (H : IsPullback (𝟙 X) (𝟙 X) j j) {D : Type*} [Category* D]
    (G : D ⥤ SmallEtaleAbelianSheaf X) (hG : LerayLevelDiagram (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0)) (ν : D) :
    let Λ := G.obj ν
    (lerayDominatedNatIso j p j hj (𝟙 X) H (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0)
        hG).hom.app ν ≫
      (derivedPush p).map ((exactPlusSingleNatIso (shriek j) 0).hom.app Λ) ≫
      (rightDerivedExactNatIso (smallEtalePushforward p)).hom.app ((Sp _ 0).obj ((shriek j).obj Λ)) ≫
      (exactPlusSingleNatIso (smallEtalePushforward p) 0).hom.app ((shriek j).obj Λ) =
    (derivedPush (j ≫ p)).map ((exactPlusSingleNatIso (shriek (𝟙 X)) 0).hom.app Λ) ≫
      (rightDerivedExactNatIso (smallEtalePushforward (j ≫ p))).hom.app ((Sp _ 0).obj ((shriek (𝟙 X)).obj Λ)) ≫
      (exactPlusSingleNatIso (smallEtalePushforward (j ≫ p)) 0).hom.app ((shriek (𝟙 X)).obj Λ) ≫
      (Sp _ 0).map ((smallEtalePushforward (j ≫ p)).map ((shriekIdIso X).hom.app Λ) ≫
        (smallEtalePushforwardComp j p).inv.app Λ ≫
        (smallEtalePushforward p).map ((ShriekFin.clopenIso j).inv.app Λ)) := by

  dsimp only
  have hck := lerayDominatedNatIso_eq_through (𝟙 X) j hj j H p (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0)
    hG
  have hd := (congrArg (fun e => e.hom.app ν) hck).trans (cde_hd _ _ _ _ ν)
  have hcdi := shriekPushId_single X 0 (G.obj ν)
  have hcds := sq10Exchange_clopen_trivial j H (G.obj ν)
  have hcr := concentratedRead_diagram (𝟙 X) (𝟙 X) j G ν
  have hcdo := lerayThroughOpenIso_degreeZero_diagram (𝟙 X) (𝟙 X) (𝟙 X) j hj j H p G hG ν
  have hnat := (exactPlusSingleNatIso (shriek j) 0).hom.naturality
    ((smallEtalePushforwardId X).hom.app ((shriek (𝟙 X)).obj (G.obj ν)) ≫ (shriekIdIso X).hom.app (G.obj ν))
  simp only [Functor.comp_map, Functor.id_obj] at hnat
  have hKI := cde_ki (J := pullPlus (shriek j)) (S := Sp _ 0) (J! := shriek j) hcdi hcds (Iso.inv_hom_id_app (higherDirectImageZeroIso (𝟙 X)) ((shriek (𝟙 X)).obj (G.obj ν)))
    hcr hnat
  have n1 := (rightDerivedExactNatIso (smallEtalePushforward p)).hom.naturality
    ((Sp _ 0).map ((ShriekFin.clopenIso j).hom.app (G.obj ν) ≫ (smallEtalePushforward j).map
      ((shriekIdIso X).inv.app (G.obj ν) ≫ (shriekIdIso X).inv.app ((shriek (𝟙 X)).obj (G.obj ν)) ≫
        (shriekCompIso (𝟙 X) (𝟙 X)).inv.app (G.obj ν))))
  have n2 := (exactPlusSingleNatIso (smallEtalePushforward p) 0).hom.naturality
    ((ShriekFin.clopenIso j).hom.app (G.obj ν) ≫ (smallEtalePushforward j).map
      ((shriekIdIso X).inv.app (G.obj ν) ≫ (shriekIdIso X).inv.app ((shriek (𝟙 X)).obj (G.obj ν)) ≫
        (shriekCompIso (𝟙 X) (𝟙 X)).inv.app (G.obj ν)))
  have hF4 := cde_transport (Category.id_comp (𝟙 X)).symm (j ≫ p) (G.obj ν)
  have hF5 := cde_sheaf (C := smallEtalePushforwardComp j p) (Sp (SmallEtaleAbelianSheaf S) 0)
    (Iso.inv_hom_id_app (ShriekFin.clopenIso j) (G.obj ν)) (WeilConjectures.Etale.cde_omega X (G.obj ν) (cde_eqobj (Category.id_comp (𝟙 X)) (G.obj ν)))
  exact cde_main (R := derivedPush p) hd hKI hcdo n1 n2 hF4 hF5 inferInstance

end WeilConjectures.Etale
end

end
