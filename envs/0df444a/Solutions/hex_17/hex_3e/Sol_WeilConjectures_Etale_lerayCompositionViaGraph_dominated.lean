-- Prove2me | solution 1 for WeilConjectures.Etale.lerayCompositionViaGraph_dominated
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:15:56.133766+00:00
-- url     : https://prove2.me/submissions/d4e623ac-839b-4e44-a5e9-3ac13af6e0ee

import Mathlib
import Definitions.hex_80.hex_7f.Def_WeilConjectures_Etale_LerayCompositionViaModelHeavy
import Theorems.hex_07.hex_32.Thm_WeilConjectures_Etale_L2_lerayThroughOpenIso_dominated
import Theorems.hex_55.hex_78.Thm_WeilConjectures_Etale_lerayDominatedNatIso_cocycle
import Theorems.hex_70.hex_c0.Thm_WeilConjectures_Etale_lerayIndependentNatIso_eq_dominated
import Theorems.hex_41.hex_a3.Thm_WeilConjectures_Etale_lerayIndependentNatIso_trans

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayCompositionViaGraph_dominated`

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
open WeilConjectures.TraceFormula.Glue (locallyProjective_comp_closed locallyProjective_pullback_fst)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram lerayDominatedNatIso lerayIndependentNatIso LerayCompactificationGraph)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in
private theorem viaModel_eq {K : Type} [Field K] [PerfectField K]
    {X Y S P Q M : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] (hr : LocallyProjective K r)
    (G : LerayCompactificationGraph w j p k q (i ≫ r))
    (v : X ⟶ pullback G.b k) [IsOpenImmersion v] (h₁ : v ≫ pullback.fst G.b k = G.u)
    (h₂ : v ≫ pullback.snd G.b k = i ≫ r) {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E)
    [IsProper (pullback.snd G.b k)] [LocallyOfFiniteType (r ≫ (k ≫ (q ≫ w)))]
    [LocallyOfFiniteType (pullback.snd G.b k ≫ (k ≫ (q ≫ w)))]
    (hs : LocallyProjective K (pullback.snd G.b k)) :
    lerayCompositionViaModel w j p k q i r hr G v h₁ h₂ E hE =
      (lerayDominatedNatIso j p G.a G.leftProjective G.u G.leftSquare E hE).symm ≪≫
        (eqToIso (by rw [lerayShriekAb_congr' h₁, G.overBase])).symm ≪≫
        lerayThroughOpenIso (pullback.fst G.b k) (pullback.snd G.b k) G.b G.rightProjective k
          (IsPullback.of_hasPullback G.b k) v q E hE ≪≫
        (Functor.associator E (lerayShriekAb v (pullback.snd G.b k)) (lerayShriekAb k q)).symm ≪≫
        Functor.isoWhiskerRight (lerayIndependentNatIso (k ≫ (q ≫ w)) v (pullback.snd G.b k) i r hs hr h₂
          E hE) (lerayShriekAb k q) ≪≫
        Functor.associator E (lerayShriekAb i r) (lerayShriekAb k q) :=
  rfl

private theorem dom_congr {K : Type} [Field K] [PerfectField K] {X P T S : Scheme.{0}}
    {j₁ j₂ : X ⟶ P} (hj : j₁ = j₂) [IsOpenImmersion j₁] [IsOpenImmersion j₂] {p₁ p₂ : P ⟶ S} (hp : p₁ = p₂)
    (a : T ⟶ P) [IsProper a] (ha : LocallyProjective K a)
    {u₁ u₂ : X ⟶ T} (hu : u₁ = u₂) [IsOpenImmersion u₁] [IsOpenImmersion u₂]
    (H₁ : IsPullback u₁ (𝟙 X) a j₁) (H₂ : IsPullback u₂ (𝟙 X) a j₂)
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) :
    lerayDominatedNatIso j₁ p₁ a ha u₁ H₁ E hE =
      eqToIso (by subst hp hu; rfl) ≪≫ lerayDominatedNatIso j₂ p₂ a ha u₂ H₂ E hE ≪≫
        eqToIso (by subst hj hp; rfl) := by
  subst hj hp hu
  rw [eqToIso_refl, eqToIso_refl, Iso.refl_trans, Iso.trans_refl]

local notation:80 f " ≫[" Y "] " g:79 => @CategoryStruct.comp _ _ _ Y _ f g
local notation:80 f " ≫[" Y "; " Z "] " g:79 => @CategoryStruct.comp _ _ _ Y Z f g

private theorem fin_abs2 {𝒟 : Type*} [Category* 𝒟] {X Y S : Scheme.{0}} (x : 𝒟)
    (E : 𝒟 ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (L L'' Lir : DerivedCategory.Plus (SmallEtaleAbelianSheaf X) ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf Y))
    (A : DerivedCategory.Plus (SmallEtaleAbelianSheaf Y) ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf S)) {F0 FP1 FP1' FQ1 FQ1a FQ2 FQ2' : 𝒟 ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf S)}
    (e : FP1 ≅ F0) (hβ : FP1' = FP1) (D : FQ1 ≅ FP1') (hα : FQ1a = FQ1) (hc : FQ2 = FQ1a)
    (hf : FQ2' = FQ2) (h₅ : FQ2'.obj x = FQ1.obj x) (T : FP1' ≅ E ⋙ L ⋙ A) (ds : E ⋙ L'' ≅ E ⋙ L)
    (ind : E ⋙ L ≅ E ⋙ Lir) (h₆ : FP1' = FP1) :
    ((e.inv.app x ≫[FP1.obj x] (((eqToIso hβ).inv.app x ≫[FP1'.obj x] D.inv.app x) ≫[FQ1.obj x]
          (eqToIso hα).inv.app x)) ≫[FQ1a.obj x] (eqToIso hc).inv.app x) ≫[FQ2.obj x]
      ((eqToIso hf).inv.app x ≫[FQ2'.obj x]
        ((eqToHom h₅ ≫[FQ1.obj x; A.obj ((E ⋙ L'').obj x)] (D.hom.app x ≫[FP1'.obj x; A.obj ((E ⋙ L'').obj x)]
            (T.hom.app x ≫[(E ⋙ L ⋙ A).obj x; A.obj ((E ⋙ L'').obj x)] A.map (ds.inv.app x)))) ≫[(E ⋙ L'' ⋙ A).obj x]
          ((Functor.associator E L'' A).inv.app x ≫[((E ⋙ L'') ⋙ A).obj x]
            (A.map (ds.hom.app x ≫[(E ⋙ L).obj x] ind.hom.app x) ≫[((E ⋙ Lir) ⋙ A).obj x]
              (Functor.associator E Lir A).hom.app x)))) =
      e.inv.app x ≫[FP1.obj x] ((eqToIso h₆).inv.app x ≫[FP1'.obj x] (T.hom.app x ≫[(E ⋙ L ⋙ A).obj x]
        ((Functor.associator E L A).inv.app x ≫[((E ⋙ L) ⋙ A).obj x]
          (A.map (ind.hom.app x) ≫[((E ⋙ Lir) ⋙ A).obj x] (Functor.associator E Lir A).hom.app x)))) := by
  subst hβ hα hc hf
  simp

private theorem formula_dominated {K : Type} [Field K] [PerfectField K]
    {X Y S P Q M T Tp T'' Tp'' : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] (hr : LocallyProjective K r)
    [LocallyOfFiniteType (r ≫ (k ≫ (q ≫ w)))]
    (a : T ⟶ P) [IsProper a] (ha : LocallyProjective K a) (b : T ⟶ Q) [IsProper b]
    (hbp : LocallyProjective K b) (hab : a ≫ p = b ≫ q) (u : X ⟶ T) [hu : IsOpenImmersion u]
    (H₁ : IsPullback u (𝟙 X) a j)
    (t : Tp ⟶ T) [IsOpenImmersion t] (s : Tp ⟶ Y) [IsProper s] [LocallyOfFiniteType (s ≫ (k ≫ (q ≫ w)))]
    (hs : LocallyProjective K s) (Hts : IsPullback t s b k)
    (v : X ⟶ Tp) [IsOpenImmersion v] (hvt : v ≫ t = u) (hvs : v ≫ s = i ≫ r)
    (ρ : T'' ⟶ T) [IsProper ρ] (hρ : LocallyProjective K ρ)
    (a'' : T'' ⟶ P) [IsProper a''] (ha'' : LocallyProjective K a'') (hρa : ρ ≫ a = a'')
    (b'' : T'' ⟶ Q) [IsProper b''] (hb'' : LocallyProjective K b'') (hρb : ρ ≫ b = b'')
    (hab'' : a'' ≫ p = b'' ≫ q) (u'' : X ⟶ T'') [hu'' : IsOpenImmersion u''] (H₁'' : IsPullback u'' (𝟙 X) a'' j)
    (t'' : Tp'' ⟶ T'') [IsOpenImmersion t''] (s'' : Tp'' ⟶ Y) [IsProper s'']
    [LocallyOfFiniteType (s'' ≫ (k ≫ (q ≫ w)))] (hs'' : LocallyProjective K s'')
    (Hts'' : IsPullback t'' s'' b'' k) (v'' : X ⟶ Tp'') [IsOpenImmersion v''] (hvt'' : v'' ≫ t'' = u'')
    (hvs'' : v'' ≫ s'' = i ≫ r)
    (ρT : Tp'' ⟶ Tp) [IsProper ρT] (hρT : LocallyProjective K ρT) (hρs : ρT ≫ s = s'')
    (Ht : IsPullback t'' ρT ρ t) (Hv : IsPullback v'' (𝟙 X) ρT v) (Hvt : IsPullback (v'' ≫ t'') (𝟙 X) ρ (v ≫ t))
    {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E) :
    ((lerayDominatedNatIso j p a'' ha'' u'' H₁'' E hE).symm ≪≫
        (eqToIso (by rw [lerayShriekAb_congr' hvt'', hab''])).symm ≪≫
        lerayThroughOpenIso t'' s'' b'' hb'' k Hts'' v'' q E hE ≪≫
        (Functor.associator E (lerayShriekAb v'' s'') (lerayShriekAb k q)).symm ≪≫
        Functor.isoWhiskerRight (lerayIndependentNatIso (k ≫ (q ≫ w)) v'' s'' i r hs'' hr hvs'' E hE)
          (lerayShriekAb k q) ≪≫
        Functor.associator E (lerayShriekAb i r) (lerayShriekAb k q) :
        E ⋙ lerayShriekAb j p ≅ E ⋙ lerayShriekAb i r ⋙ lerayShriekAb k q) =
      ((lerayDominatedNatIso j p a ha u H₁ E hE).symm ≪≫
        (eqToIso (by rw [lerayShriekAb_congr' hvt, hab])).symm ≪≫
        lerayThroughOpenIso t s b hbp k Hts v q E hE ≪≫
        (Functor.associator E (lerayShriekAb v s) (lerayShriekAb k q)).symm ≪≫
        Functor.isoWhiskerRight (lerayIndependentNatIso (k ≫ (q ≫ w)) v s i r hs hr hvs E hE)
          (lerayShriekAb k q) ≪≫
        Functor.associator E (lerayShriekAb i r) (lerayShriekAb k q) :
        E ⋙ lerayShriekAb j p ≅ E ⋙ lerayShriekAb i r ⋙ lerayShriekAb k q) := by
  subst hρa hρb hρs hvt hvt''
  have e1 : hu = IsOpenImmersion.comp v t := rfl
  have e2 : hu'' = IsOpenImmersion.comp v'' t'' := rfl
  subst e1 e2

  have c1 := lerayDominatedNatIso_cocycle (j := j) (p := p) (a₁ := a) (ha₁ := ha)
    (u₁ := v ≫ t) (H₁ := H₁) (r := ρ) (hr := hρ) (u₃ := v'' ≫ t'') (H₃ := Hvt) (hra := ha'')
    (H₁₃ := H₁'') (E := E) (hE := hE)

  have h₁₂ : v'' ≫ ρT ≫ s = v ≫ s := by rw [hvs'', hvs]
  have c2 := lerayIndependentNatIso_trans (k ≫ (q ≫ w)) v'' (ρT ≫ s) v s i r hs'' hs hr h₁₂ hvs E hE
  have c4 := lerayIndependentNatIso_eq_dominated (k ≫ (q ≫ w)) v s v'' ρT hρT hs'' hs h₁₂ Hv E hE

  have c6 := dom_congr (rfl : v ≫ t = v ≫ t) hab ρ hρ (rfl : v'' ≫ t'' = v'' ≫ t'') Hvt Hvt E hE
  have c7 := fun x ↦ L2.lerayThroughOpenIso_dominated v t s b hbp k Hts q ρ hρ ρT hρT t'' v'' Ht Hv Hvt
    Hts'' hb'' E hE x
  apply Iso.ext
  apply NatTrans.ext
  funext x
  simp only [Iso.trans_hom]
  repeat rw [Iso.symm_hom]
  repeat rw [NatTrans.comp_app]
  have c1x := congrArg (fun α ↦ α.inv.app x) c1
  rw [Iso.trans_inv, Iso.trans_inv, NatTrans.comp_app, NatTrans.comp_app] at c1x
  have c6x := congrArg (fun α ↦ α.inv.app x) c6
  rw [Iso.trans_inv, Iso.trans_inv, NatTrans.comp_app, NatTrans.comp_app] at c6x
  have c24 : lerayIndependentNatIso (k ≫ (q ≫ w)) v'' (ρT ≫ s) i r hs'' hr hvs'' E hE =
      lerayDominatedNatIso v s ρT hρT v'' Hv E hE ≪≫ lerayIndependentNatIso (k ≫ (q ≫ w)) v s i r hs hr hvs E hE := by
    rw [← c4, c2]
  have c24x := congrArg (fun α ↦ α.hom.app x) c24
  rw [Iso.trans_hom, NatTrans.comp_app] at c24x
  rw [Functor.isoWhiskerRight_hom, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Functor.whiskerRight_app]
  rw [c24x, c1x, c6x, c7 x]
  exact fin_abs2 x E _ _ _ (lerayShriekAb k q) _ _ _ _ _ _ _ _ _ _ _

/-- Invariance of the composition via a graph datum under domination -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X Y S P Q M : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] (hr : LocallyProjective K r)
    (G'' G : LerayCompactificationGraph w j p k q (i ≫ r)) (ρ : G''.T ⟶ G.T) [IsProper ρ]
    (hρ : LocallyProjective K ρ) (hu : G''.u ≫ ρ = G.u) (hρa : ρ ≫ G.a = G''.a) (hρb : ρ ≫ G.b = G''.b)
    {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E) :
    lerayCompositionViaGraph w j p k q i r hr G'' E hE = lerayCompositionViaGraph w j p k q i r hr G E hE := by

  have : LocallyOfFiniteType (k ≫ (q ≫ w)) := inferInstance
  have : LocallyOfFiniteType (r ≫ (k ≫ (q ≫ w))) := inferInstance
  have : IsProper (pullback.snd G.b k) := MorphismProperty.pullback_snd _ _ inferInstance
  have : IsProper (pullback.snd G''.b k) := MorphismProperty.pullback_snd _ _ inferInstance
  have : LocallyOfFiniteType (pullback.snd G.b k ≫ (k ≫ (q ≫ w))) := inferInstance
  have : LocallyOfFiniteType (pullback.snd G''.b k ≫ (k ≫ (q ≫ w))) := inferInstance
  have hs : LocallyProjective K (pullback.snd G.b k) := by
    have e := locallyProjective_comp_closed (pullbackSymmetry G.b k).hom
      (locallyProjective_pullback_fst k G.b (q ≫ w) G.rightProjective)
    simpa only [pullbackSymmetry_hom_comp_fst] using e
  have hs'' : LocallyProjective K (pullback.snd G''.b k) := by
    have e := locallyProjective_comp_closed (pullbackSymmetry G''.b k).hom
      (locallyProjective_pullback_fst k G''.b (q ≫ w) G''.rightProjective)
    simpa only [pullbackSymmetry_hom_comp_fst] using e

  have := isOpenImmersion_graphLift G
  have := isOpenImmersion_graphLift G''
  unfold lerayCompositionViaGraph
  rw [viaModel_eq w j p k q i r hr G'' _ _ _ E hE hs'', viaModel_eq w j p k q i r hr G _ _ _ E hE hs]

  obtain ⟨ρT, hρT⟩ : ∃ m, m = pullback.map G''.b k G.b k ρ (𝟙 Y) (𝟙 Q)
      (by rw [Category.comp_id, hρb]) (by rw [Category.comp_id, Category.id_comp]) := ⟨_, rfl⟩
  have hρTs : ρT ≫ pullback.snd G.b k = pullback.snd G''.b k := by
    rw [hρT, pullback.lift_snd, Category.comp_id]
  have hρTt : ρT ≫ pullback.fst G.b k = pullback.fst G''.b k ≫ ρ := by
    rw [hρT, pullback.lift_fst]
  have Hc : IsPullback (pullback.fst G''.b k) (ρT ≫ pullback.snd G.b k) (ρ ≫ G.b) k := by
    rw [hρTs, hρb]; exact IsPullback.of_hasPullback _ _
  have Ht : IsPullback (pullback.fst G''.b k) ρT ρ (pullback.fst G.b k) :=
    IsPullback.of_bot Hc hρTt.symm (IsPullback.of_hasPullback G.b k)
  have : IsProper ρT := MorphismProperty.of_isPullback (P := @IsProper) Ht inferInstance
  have hρTp : LocallyProjective K ρT := by
    have : LocallyOfFiniteType (pullback.fst G.b k ≫ G.a ≫ p ≫ w) := inferInstance
    have e := locallyProjective_comp_closed Ht.flip.isoPullback.hom
      (locallyProjective_pullback_fst (pullback.fst G.b k) ρ (G.a ≫ p ≫ w) hρ)
    rwa [IsPullback.isoPullback_hom_fst] at e
  have H : IsPullback G''.u (𝟙 X) ρ G.u := by
    refine IsPullback.of_bot ?_ (by rw [hu, Category.id_comp]) G.leftSquare
    rw [Category.comp_id, hρa]; exact G''.leftSquare
  have hvv : pullback.lift G''.u (i ≫ r) G''.right ≫ ρT = pullback.lift G.u (i ≫ r) G.right := by
    apply pullback.hom_ext
    · rw [Category.assoc, hρTt, pullback.lift_fst_assoc, pullback.lift_fst]; exact hu
    · rw [Category.assoc, hρTs, pullback.lift_snd, pullback.lift_snd]
  have Hvt : IsPullback (pullback.lift G''.u (i ≫ r) G''.right ≫ pullback.fst G''.b k) (𝟙 X) ρ
      (pullback.lift G.u (i ≫ r) G.right ≫ pullback.fst G.b k) := by
    rw [pullback.lift_fst, pullback.lift_fst]; exact H
  have Hv : IsPullback (pullback.lift G''.u (i ≫ r) G''.right) (𝟙 X) ρT (pullback.lift G.u (i ≫ r) G.right) :=
    IsPullback.of_right Hvt (by rw [hvv, Category.id_comp]) Ht
  exact formula_dominated w j p k q i r hr G.a G.leftProjective G.b G.rightProjective G.overBase G.u
    G.leftSquare (pullback.fst G.b k) (pullback.snd G.b k) hs (IsPullback.of_hasPullback G.b k)
    (pullback.lift G.u (i ≫ r) G.right) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    ρ hρ G''.a G''.leftProjective hρa G''.b G''.rightProjective hρb G''.overBase G''.u G''.leftSquare
    (pullback.fst G''.b k) (pullback.snd G''.b k) hs'' (IsPullback.of_hasPullback G''.b k)
    (pullback.lift G''.u (i ≫ r) G''.right) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    ρT hρTp hρTs Ht Hv Hvt E hE

end WeilConjectures.Etale
end

end
