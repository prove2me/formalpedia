-- Prove2me | solution 1 for WeilConjectures.Etale.lerayProjectiveCompositionNatIso_changeFirst
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:40:52.206914+00:00
-- url     : https://prove2.me/submissions/66f61b33-c5b3-4321-9d6a-6e1720f15a25

import Mathlib
import Theorems.hex_41.hex_a3.Thm_WeilConjectures_Etale_lerayIndependentNatIso_trans
import Theorems.hex_9a.hex_08.Thm_WeilConjectures_Etale_lerayProjectiveCompositionNatIso_eq_viaGraph
import Theorems.hex_06.hex_c8.Thm_WeilConjectures_Etale_lerayProjectiveCompositionNatIso_eq_viaGraph_any

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayProjectiveCompositionNatIso_changeFirst`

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
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram lerayDominatedNatIso lerayIndependentNatIso LerayCompactificationGraph lerayProjectiveCompositionNatIso lerayCompactificationGraph)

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

set_option backward.isDefEq.respectTransparency.types false in
private theorem viaModel_congr_v {K : Type} [Field K] [PerfectField K]
    {X Y S P Q M : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] (hr : LocallyProjective K r)
    (G : LerayCompactificationGraph w j p k q (i ≫ r))
    (v v' : X ⟶ pullback G.b k) (hv : v = v') [IsOpenImmersion v] [IsOpenImmersion v']
    (h₁ : v ≫ pullback.fst G.b k = G.u) (h₂ : v ≫ pullback.snd G.b k = i ≫ r)
    (h₁' : v' ≫ pullback.fst G.b k = G.u) (h₂' : v' ≫ pullback.snd G.b k = i ≫ r)
    {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E) :
    lerayCompositionViaModel w j p k q i r hr G v h₁ h₂ E hE =
      lerayCompositionViaModel w j p k q i r hr G v' h₁' h₂' E hE := by
  subst hv
  rfl

private theorem whisker_trans_abs {𝒟 𝒳 𝒴 𝒮 : Type*} [Category* 𝒟] [Category* 𝒳] [Category* 𝒴] [Category* 𝒮]
    (E : 𝒟 ⥤ 𝒳) {L₀ L₁ L₂ : 𝒳 ⥤ 𝒴} (B : 𝒴 ⥤ 𝒮) {F G₁ G₂ : 𝒟 ⥤ 𝒮} (d : F ≅ G₁) (e : G₁ ≅ G₂)
    (P : G₂ ≅ E ⋙ L₀ ⋙ B) (I₁ : E ⋙ L₀ ≅ E ⋙ L₁) (I₂ : E ⋙ L₁ ≅ E ⋙ L₂) :
    d ≪≫ e ≪≫ P ≪≫ (Functor.associator E L₀ B).symm ≪≫ Functor.isoWhiskerRight (I₁ ≪≫ I₂) B ≪≫
        Functor.associator E L₂ B =
      (d ≪≫ e ≪≫ P ≪≫ (Functor.associator E L₀ B).symm ≪≫ Functor.isoWhiskerRight I₁ B ≪≫
        Functor.associator E L₁ B) ≪≫
        (Functor.associator E L₁ B).symm ≪≫ Functor.isoWhiskerRight I₂ B ≪≫ Functor.associator E L₂ B := by
  ext x
  simp

private abbrev graphRetarget {K : Type} [Field K] {X Y P Q S : Scheme.{0}} {w : S ⟶ Spec (.of K)} {j : X ⟶ P}
    {p : P ⟶ S} {k : Y ⟶ Q} {q : Q ⟶ S} {f f' : X ⟶ Y} (G : LerayCompactificationGraph w j p k q f)
    (hf : f = f') : LerayCompactificationGraph w j p k q f' where
  T := G.T
  u := G.u
  a := G.a
  b := G.b
  left := G.left
  right := by rw [← hf]; exact G.right
  overBase := G.overBase
  leftSquare := G.leftSquare
  leftProjective := G.leftProjective
  rightProjective := G.rightProjective

/-- Changing the model of the first step in the Leray composition isomorphism -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X Y S P Q M M' : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    (i' : X ⟶ M') [IsOpenImmersion i'] (r' : M' ⟶ Y) [IsProper r']
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (hr' : LocallyProjective K r') (hf : i ≫ r = i' ≫ r')
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) (h' : j ≫ p = ((i' ≫ r') ≫ k) ≫ q) {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E) :
    lerayProjectiveCompositionNatIso w j p k q i' r' hp hq hr' h' E hE =
      lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h E hE ≪≫
        (Functor.associator E (lerayShriekAb i r) (lerayShriekAb k q)).symm ≪≫
        Functor.isoWhiskerRight (lerayIndependentNatIso (k ≫ (q ≫ w)) i r i' r' hr hr' hf E hE)
          (lerayShriekAb k q) ≪≫
        Functor.associator E (lerayShriekAb i' r') (lerayShriekAb k q) := by
  have : LocallyOfFiniteType (k ≫ (q ≫ w)) := inferInstance
  have : LocallyOfFiniteType (r ≫ (k ≫ (q ≫ w))) := inferInstance
  have : LocallyOfFiniteType (r' ≫ (k ≫ (q ≫ w))) := inferInstance
  rw [lerayProjectiveCompositionNatIso_eq_viaGraph_any w j p k q i' r' hp hq hr' h'
    (graphRetarget (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h) hf) E hE,
    lerayProjectiveCompositionNatIso_eq_viaGraph]
  unfold lerayCompositionViaGraph
  have := isOpenImmersion_graphLift (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h)
  have := isOpenImmersion_graphLift (graphRetarget (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h) hf)
  rw [viaModel_congr_v w j p k q i' r' hr'
    (graphRetarget (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h) hf) _
    (pullback.lift (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).u (i ≫ r)
      (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).right)
    (by apply pullback.hom_ext <;> simp [graphRetarget, hf]) _ _
    (pullback.lift_fst _ _ _) (by rw [pullback.lift_snd, hf])]
  have : IsProper (pullback.snd (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).b k) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  have : LocallyOfFiniteType (pullback.snd (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).b k ≫
      (k ≫ (q ≫ w))) := inferInstance
  have hs : LocallyProjective K (pullback.snd (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).b k) := by
    have e := locallyProjective_comp_closed (pullbackSymmetry _ k).hom
      (locallyProjective_pullback_fst k _ (q ≫ w) (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).rightProjective)
    simpa only [pullbackSymmetry_hom_comp_fst] using e
  rw [viaModel_eq w j p k q i' r' hr' (graphRetarget (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h) hf)
      _ _ _ E hE hs,
    viaModel_eq w j p k q i r hr (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h) _ _ _ E hE hs,
    ← lerayIndependentNatIso_trans (k ≫ (q ≫ w)) _ _ i r i' r' hs hr hr' (pullback.lift_snd _ _ _) hf E hE]
  exact whisker_trans_abs E (lerayShriekAb k q) _ _ _ _ _

end WeilConjectures.Etale
end

end
