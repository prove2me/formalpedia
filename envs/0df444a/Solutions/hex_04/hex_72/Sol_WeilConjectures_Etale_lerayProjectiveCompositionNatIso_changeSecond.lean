-- Prove2me | solution 1 for WeilConjectures.Etale.lerayProjectiveCompositionNatIso_changeSecond
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:54:04.688334+00:00
-- url     : https://prove2.me/submissions/1db87b2b-0c49-476b-8cf2-da9ba024cae9

import Mathlib
import Theorems.hex_fe.hex_86.Thm_WeilConjectures_Etale_cKa_lerayProjectiveCompositionNatIso_changeSecond_corner
import Theorems.hex_9a.hex_76.Thm_WeilConjectures_Etale_exists_changeSecond_data
import Theorems.hex_d7.hex_e8.Thm_WeilConjectures_Etale_lerayIndependentNatIso_natural
import Theorems.hex_39.hex_75.Thm_WeilConjectures_Etale_lerayProjectiveCompositionNatIso_changeFirst

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayProjectiveCompositionNatIso_changeSecond`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram lerayIndependentNatIso lerayProjectiveCompositionNatIso)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private lemma ind_congr_w {K : Type} [Field K] [PerfectField K] {X P Q S : Scheme.{0}}
    (w₁ w₂ : S ⟶ Spec (.of K)) (e : w₁ = w₂)
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : X ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    [LocallyOfFiniteType (p ≫ w₁)] [LocallyOfFiniteType (q ≫ w₁)]
    [LocallyOfFiniteType (p ≫ w₂)] [LocallyOfFiniteType (q ≫ w₂)]
    [TopologicalSpace.NoetherianSpace X]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (h : j ≫ p = k ≫ q)
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) :
    lerayIndependentNatIso w₁ j p k q hp hq h E hE = lerayIndependentNatIso w₂ j p k q hp hq h E hE := by
  subst e
  rfl

private theorem ck_main_abs {𝒟 𝒳 𝒴 𝒮 : Type*} [Category* 𝒟] [Category* 𝒳] [Category* 𝒴] [Category* 𝒮]
    (E : 𝒟 ⥤ 𝒳) (L L' : 𝒳 ⥤ 𝒴) (Lk Lk' : 𝒴 ⥤ 𝒮) (Lj : 𝒳 ⥤ 𝒮)
    (CLk : E ⋙ Lj ≅ E ⋙ L ⋙ Lk) (CLk' : E ⋙ Lj ≅ E ⋙ L ⋙ Lk')
    (CL'k : E ⋙ Lj ≅ E ⋙ L' ⋙ Lk) (CL'k' : E ⋙ Lj ≅ E ⋙ L' ⋙ Lk')
    (indI indI' : E ⋙ L ≅ E ⋙ L') (ind₀ : (E ⋙ L) ⋙ Lk ≅ (E ⋙ L) ⋙ Lk')
    (ind₁ : (E ⋙ L') ⋙ Lk ≅ (E ⋙ L') ⋙ Lk')
    (hCi : CL'k = CLk ≪≫ (Functor.associator E L Lk).symm ≪≫ Functor.isoWhiskerRight indI Lk ≪≫
      Functor.associator E L' Lk)
    (hCi' : CL'k' = CLk' ≪≫ (Functor.associator E L Lk').symm ≪≫ Functor.isoWhiskerRight indI' Lk' ≪≫
      Functor.associator E L' Lk')
    (hI : indI' = indI)
    (hka : CL'k' = CL'k ≪≫ (Functor.associator E L' Lk).symm ≪≫ ind₁ ≪≫ Functor.associator E L' Lk')
    (hnat : Functor.whiskerRight indI.hom Lk ≫ ind₁.hom = ind₀.hom ≫ Functor.whiskerRight indI.hom Lk') :
    CLk' = CLk ≪≫ (Functor.associator E L Lk).symm ≪≫ ind₀ ≪≫ Functor.associator E L Lk' := by
  subst hI
  have e₁ : CLk' = CL'k' ≪≫ ((Functor.associator E L Lk').symm ≪≫ Functor.isoWhiskerRight indI' Lk' ≪≫
      Functor.associator E L' Lk').symm := by
    rw [hCi']
    ext x
    simp
  have hind₁ : ind₁ = (Functor.isoWhiskerRight indI' Lk).symm ≪≫ ind₀ ≪≫ Functor.isoWhiskerRight indI' Lk' := by
    ext1
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerRight_inv]
    rw [← hnat, ← Category.assoc, ← Functor.whiskerRight_comp, Iso.inv_hom_id, Functor.whiskerRight_id',
      Category.id_comp]
  clear hCi' hnat
  subst e₁ hka hCi hind₁
  ext x
  simp

/-- Changing the model of the second step in the Leray composition isomorphism -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X Y S P Q Q' M : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (k' : Y ⟶ Q') [IsOpenImmersion k'] (q' : Q' ⟶ S) [IsProper q']
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)] [LocallyOfFiniteType (q' ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hq' : LocallyProjective K q')
    (hr : LocallyProjective K r) (hk : k ≫ q = k' ≫ q')
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) (h' : j ≫ p = ((i ≫ r) ≫ k') ≫ q')
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) :
    lerayProjectiveCompositionNatIso w j p k' q' i r hp hq' hr h' E hE =
      lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h E hE ≪≫
        (Functor.associator E (lerayShriekAb i r) (lerayShriekAb k q)).symm ≪≫
        lerayIndependentNatIso w k q k' q' hq hq' hk (E ⋙ lerayShriekAb i r)
          (lerayLevelDiagram_comp_shriek i r E hE) ≪≫
        Functor.associator E (lerayShriekAb i r) (lerayShriekAb k' q') := by
  obtain ⟨W, T, A, uW, α, β, u, a, c, t, r₀, i₀, _, _, _, hα, hβ, hαβ, Hα, Hβ, _, _, _, _, ha, hc, hcα,
    hcβ, hu, hac, Hu, _, _, hr₀, Ht, _, hit, hir⟩ :=
    exists_changeSecond_data w j p k q k' q' hp hq hq' hk (i ≫ r) h
  have hf : i ≫ r = (i₀ ≫ 𝟙 A) ≫ (r₀ ≫ 𝟙 Y) := by simp [hir]
  have hr' : LocallyProjective K (r₀ ≫ 𝟙 Y) := by rw [Category.comp_id]; exact hr₀
  have h₀ : j ≫ p = (((i₀ ≫ 𝟙 A) ≫ (r₀ ≫ 𝟙 Y)) ≫ k) ≫ q := by rw [← hf]; exact h
  have h₀' : j ≫ p = (((i₀ ≫ 𝟙 A) ≫ (r₀ ≫ 𝟙 Y)) ≫ k') ≫ q' := by rw [← hf]; exact h'
  have ci := lerayProjectiveCompositionNatIso_changeFirst w j p k q i r (i₀ ≫ 𝟙 A) (r₀ ≫ 𝟙 Y) hp hq hr hr'
    hf h h₀ E hE
  have ci' := lerayProjectiveCompositionNatIso_changeFirst w j p k' q' i r (i₀ ≫ 𝟙 A) (r₀ ≫ 𝟙 Y) hp hq' hr
    hr' hf h' h₀' E hE
  have hI := ind_congr_w (k' ≫ (q' ≫ w)) (k ≫ (q ≫ w)) (by rw [reassoc_of% hk]) i r (i₀ ≫ 𝟙 A) (r₀ ≫ 𝟙 Y)
    hr hr' hf E hE
  have ka := cKa.lerayProjectiveCompositionNatIso_changeSecond_corner w j p k q k' q' hp hq hq' hk uW α β
    hα hβ hαβ Hα Hβ (α ≫ q ≫ w) u a c ha hc hcα hcβ hu hac Hu t r₀ hr₀ Ht i₀ hit hr' h₀ h₀' E hE
  have nat := lerayIndependentNatIso_natural w k q k' q' hq hq' hk (E ⋙ lerayShriekAb i r)
    (E ⋙ lerayShriekAb (i₀ ≫ 𝟙 A) (r₀ ≫ 𝟙 Y)) (lerayLevelDiagram_comp_shriek i r E hE)
    (lerayLevelDiagram_comp_shriek (i₀ ≫ 𝟙 A) (r₀ ≫ 𝟙 Y) E hE)
    (lerayIndependentNatIso (k ≫ (q ≫ w)) i r (i₀ ≫ 𝟙 A) (r₀ ≫ 𝟙 Y) hr hr' hf E hE).hom
  exact ck_main_abs E (lerayShriekAb i r) (lerayShriekAb (i₀ ≫ 𝟙 A) (r₀ ≫ 𝟙 Y)) (lerayShriekAb k q)
    (lerayShriekAb k' q') (lerayShriekAb j p)
    (lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h E hE)
    (lerayProjectiveCompositionNatIso w j p k' q' i r hp hq' hr h' E hE)
    (lerayProjectiveCompositionNatIso w j p k q (i₀ ≫ 𝟙 A) (r₀ ≫ 𝟙 Y) hp hq hr' h₀ E hE)
    (lerayProjectiveCompositionNatIso w j p k' q' (i₀ ≫ 𝟙 A) (r₀ ≫ 𝟙 Y) hp hq' hr' h₀' E hE)
    (lerayIndependentNatIso (k ≫ (q ≫ w)) i r (i₀ ≫ 𝟙 A) (r₀ ≫ 𝟙 Y) hr hr' hf E hE)
    (lerayIndependentNatIso (k' ≫ (q' ≫ w)) i r (i₀ ≫ 𝟙 A) (r₀ ≫ 𝟙 Y) hr hr' hf E hE)
    (lerayIndependentNatIso w k q k' q' hq hq' hk (E ⋙ lerayShriekAb i r)
      (lerayLevelDiagram_comp_shriek i r E hE))
    (lerayIndependentNatIso w k q k' q' hq hq' hk (E ⋙ lerayShriekAb (i₀ ≫ 𝟙 A) (r₀ ≫ 𝟙 Y))
      (lerayLevelDiagram_comp_shriek (i₀ ≫ 𝟙 A) (r₀ ≫ 𝟙 Y) E hE))
    ci ci' hI ka nat

end WeilConjectures.Etale
end

end
