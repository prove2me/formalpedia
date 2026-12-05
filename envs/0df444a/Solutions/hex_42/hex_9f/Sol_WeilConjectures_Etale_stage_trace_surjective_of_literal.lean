-- Prove2me | solution 1 for WeilConjectures.Etale.stage_trace_surjective_of_literal
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T01:06:12.718738+00:00
-- url     : https://prove2.me/submissions/7eb6f8ab-b342-4872-a4f5-cf58d223e2d0

import Mathlib
import Definitions.hex_9b.hex_c2.Def_WeilConjectures_Etale_ChartTraceZHeavy
import Theorems.hex_b9.hex_3a.Thm_WeilConjectures_Etale_sheafFiber_surjective_of_algPt
import Theorems.hex_e6.hex_97.Thm_WeilConjectures_Etale_shriekGenMap_aug_eq_etaleAug
import Theorems.hex_37.hex_c8.Thm_WeilConjectures_Etale_stage_aug_natural

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.stage_trace_surjective_of_literal`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.P1Proper.ElemFib WeilConjectures.Etale.ShStalk
open WeilConjectures.Etale.TorsionColim (zmodAb)
open WeilConjectures.HigherDirectImage.Curve

namespace WeilConjectures.Etale

private theorem stage_surj_chain {C D : Type*} [Category* C] [Category* D]
    (R : C ⥤ D) (F : D ⥤ Ab.{1}) {X Y Z U X₁ : C} {V V₁ : D}
    (m : X ⟶ Y) (aug : Y ⟶ Z) (b : Z ⟶ U) (T : R.obj U ⟶ V)
    (pre : X ≅ X₁) (post : V ≅ V₁) (act : X₁ ⟶ U)
    (h : m ≫ aug ≫ b = pre.hom ≫ act)
    (hs : Function.Surjective (F.map (R.map act ≫ T))) :
    Function.Surjective (F.map (R.map m ≫ R.map aug ≫ (R.map b ≫ T ≫ post.hom))) := by
  have w : R.map m ≫ R.map aug ≫ (R.map b ≫ T ≫ post.hom) =
      (R.map pre.hom) ≫ (R.map act ≫ T) ≫ post.hom := by
    calc
      _ = R.map (m ≫ aug ≫ b) ≫ T ≫ post.hom := by
        simp only [Functor.map_comp, Category.assoc]
      _ = _ := by rw [h, Functor.map_comp, Category.assoc, Category.assoc]
  rw [w, F.map_comp, F.map_comp]
  simpa only [ConcreteCategory.coe_comp] using
    ((ConcreteCategory.bijective_of_isIso (F.map post.hom)).surjective.comp hs).comp
      (ConcreteCategory.bijective_of_isIso (F.map (R.map pre.hom))).surjective

set_option backward.isDefEq.respectTransparency.types false in

/-- Surjectivity of the stage trace from the literal reading -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K] [PerfectField K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {X P W₀' V : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (u : X ⟶ Spec (.of (Polynomial A))) [Flat u] [LocallyOfFinitePresentation u]
    (c : Model u) [IsFinite c.p] (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of A)) [IsProper p]
    (fac : j ≫ p = u ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)))
    (hf : LocallyProjective K p) (ν : ℕ) {ζ : A} (hζ : ζ ^ (ℓ ^ (ν + 1)) = 1)
    (hu : ∀ k : ℕ, 0 < k → k < (ℓ ^ (ν + 1)) → IsUnit (ζ ^ k - 1))
    (E : (zmodAb.{0} (ℓ ^ (ν + 1))) ≅ ((CurveTr.Lseq ℓ).obj ν))
    (J : W₀' ⟶ X) [AlgebraicGeometry.Etale J] (g : V ⟶ W₀') [AlgebraicGeometry.Etale g]
    {Ω₀ : Type} [Field Ω₀] [IsSepClosed Ω₀] (x : Spec (.of Ω₀) ⟶ Spec (.of A))
    (hS : Function.Surjective ((Scheme.pointSmallEtale (algPt (Spec (.of A)) (x default))).sheafFiber.map
      ((RfShriek.higher j p 2).map (etaleAug (g ≫ J) ((CurveTr.Lseq ℓ).obj ν)) ≫
        affineLineChartTrace ℓ K hℓ A u c {P := P, j := j, p := p, fac := fac} hf ν hζ hu))) :
    Function.Surjective ((Scheme.pointSmallEtale x).sheafFiber.map
      ((RfShriek.higher j p 2).map (shriekGenMap ℓ J g ν) ≫
        (RfShriek.higher j p 2).map ((shriekGenIso ℓ J ν).hom ≫ genHomOf (ℓ ^ (ν + 1)) (termIso J).inv ≫ (genShriekIso J (ℓ ^ (ν + 1)) (termObj W₀')).hom ≫ (shriek J).map (genTermIso W₀' (ℓ ^ (ν + 1))).hom ≫ etaleAug J (zmodAb (ℓ ^ (ν + 1)))) ≫
        chartTraceZ ℓ K hℓ A u c j p fac hf ν hζ hu E)) := by
  obtain ⟨θ, hθ⟩ := WeilConjectures.Etale.shriekGenMap_aug_eq_etaleAug ℓ J g ν
  have h₁ : etaleAug (g ≫ J) (zmodAb.{0} (ℓ ^ (ν + 1))) ≫ (Const X).map E.hom =
      (shriek (g ≫ J)).map ((Const V).map E.hom) ≫ etaleAug (g ≫ J) ((CurveTr.Lseq ℓ).obj ν) := WeilConjectures.Etale.stage_aug_natural (g ≫ J) E.hom
  have hh : shriekGenMap ℓ J g ν ≫ ((shriekGenIso ℓ J ν).hom ≫ genHomOf (ℓ ^ (ν + 1)) (termIso J).inv ≫ (genShriekIso J (ℓ ^ (ν + 1)) (termObj W₀')).hom ≫ (shriek J).map (genTermIso W₀' (ℓ ^ (ν + 1))).hom ≫ etaleAug J (zmodAb (ℓ ^ (ν + 1)))) ≫ (Const X).map E.hom =
      (θ ≪≫ (shriek (g ≫ J)).mapIso ((Const V).mapIso E)).hom ≫ etaleAug (g ≫ J) ((CurveTr.Lseq ℓ).obj ν) := by
    rw [← Category.assoc, hθ, Category.assoc, h₁]
    exact (Category.assoc _ _ _).symm
  refine WeilConjectures.Etale.sheafFiber_surjective_of_algPt _ x ?_
  unfold chartTraceZ
  exact stage_surj_chain (RfShriek.higher j p 2)
    (Scheme.pointSmallEtale (algPt (Spec (.of A)) (x default))).sheafFiber
    (shriekGenMap ℓ J g ν) ((shriekGenIso ℓ J ν).hom ≫ genHomOf (ℓ ^ (ν + 1)) (termIso J).inv ≫ (genShriekIso J (ℓ ^ (ν + 1)) (termObj W₀')).hom ≫ (shriek J).map (genTermIso W₀' (ℓ ^ (ν + 1))).hom ≫ etaleAug J (zmodAb (ℓ ^ (ν + 1)))) ((Const X).map E.hom : const X (zmodAb.{0} (ℓ ^ (ν + 1))) ⟶ (CurveTr.Dsh ℓ X).obj ν)
    (affineLineChartTrace ℓ K hℓ A u c {P := P, j := j, p := p, fac := fac} hf ν hζ hu)
    (θ ≪≫ (shriek (g ≫ J)).mapIso ((Const V).mapIso E)) ((Const (Spec (.of A))).mapIso E.symm)
    (etaleAug (g ≫ J) ((CurveTr.Lseq ℓ).obj ν)) hh hS

end WeilConjectures.Etale
end

end
