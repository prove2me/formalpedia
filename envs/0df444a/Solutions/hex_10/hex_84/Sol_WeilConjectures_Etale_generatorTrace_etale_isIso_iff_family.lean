-- Prove2me | solution 1 for WeilConjectures.Etale.generatorTrace_etale_isIso_iff_family
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T08:45:12.843483+00:00
-- url     : https://prove2.me/submissions/c85c1947-01a0-471d-8f9e-660f5c2c8ee7

import Mathlib
import Theorems.hex_59.hex_9d.Thm_WeilConjectures_Etale_modelTraceLevels_comp_finite
import Theorems.hex_fb.hex_13.Thm_WeilConjectures_Etale_qfTraceConst_eq_etaleAug

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.generatorTrace_etale_isIso_iff_family`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

private theorem g_chase {𝒞 𝒟 ℰ : Type*} [Category* 𝒞] [Category* 𝒟] [Category* ℰ] (Sι : 𝒞 ⥤ 𝒟) (Sj : 𝒟 ⥤ ℰ)
    (S : 𝒞 ⥤ ℰ) (e : S ≅ Sι ⋙ Sj) {x y z : 𝒞} {w : 𝒟} (E : x ⟶ y) (f : y ⟶ z) (c : w ≅ Sι.obj y) :
    S.map E ≫ S.map f = S.map E ≫ e.hom.app y ≫ Sj.map c.inv ≫ Sj.map (c.hom ≫ Sι.map f) ≫ e.inv.app z := by
  rw [Sj.map_comp, Category.assoc, ← Sj.map_comp_assoc, c.inv_hom_id, Sj.map_id, Category.id_comp]
  have hn := e.hom.naturality f
  simp only [Functor.comp_map] at hn
  rw [← reassoc_of% hn, Iso.hom_inv_id_app, Category.comp_id]

set_option backward.isDefEq.respectTransparency.types false in

private theorem g_sheaf (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] {U P W U' : Scheme.{0}} (j : U ⟶ P)
    [IsOpenImmersion j] (p : P ⟶ Spec (.of K)) [IsProper p] (ι : W ⟶ U) [IsOpenImmersion ι]
    (g : U' ⟶ W) [Etale g] (m : Model g) [IsFinite m.p] [Etale (m.j ≫ m.p)] (ν : ℕ) :
    ∃ a : (shriek (canonicalModel j p ι).j).obj ((RfShriek.higher m.j m.p 0).obj ((CurveTr.Dsh ℓ U').obj ν)) ≅
        (shriek j).obj ((shriek (g ≫ ι)).obj (const U' (Lam.{0} ℓ ν))),
      (shriek (canonicalModel j p ι).j).map
          ((qfTraceConst m).app ((CurveTr.Lseq ℓ).obj ν) :
            (RfShriek.higher m.j m.p 0).obj ((CurveTr.Dsh ℓ U').obj ν) ⟶ (CurveTr.Dsh ℓ W).obj ν) =
        a.hom ≫ (shriek j).map (genTransition ι g (Lam.{0} ℓ ν)) ≫
          (shriekCompIso ι j).inv.app (const W (Lam.{0} ℓ ν)) := by
  have he := qfTraceConst_eq_etaleAug g m (Lam.{0} ℓ ν)
  let E6 : (shriek g).obj (const U' (Lam.{0} ℓ ν)) ≅
      (RfShriek.higher m.j m.p 0).obj ((CurveTr.Dsh ℓ U').obj ν) :=
    (WeilConjectures.TraceFormula.Additivity.shriekEqIso m.fac).symm.app (const U' (Lam.{0} ℓ ν)) ≪≫
      (shriekCompFiniteIso m.j m.p).app (const U' (Lam.{0} ℓ ν)) ≪≫
      (higherDirectImageZeroIso m.p).symm.app ((shriek m.j).obj (const U' (Lam.{0} ℓ ν)))
  have he' : E6.hom ≫ ((qfTraceConst m).app ((CurveTr.Lseq ℓ).obj ν) :
      (RfShriek.higher m.j m.p 0).obj ((CurveTr.Dsh ℓ U').obj ν) ⟶ (CurveTr.Dsh ℓ W).obj ν) =
      etaleAug g (Lam.{0} ℓ ν) := by
    simp only [E6, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Category.assoc]
    exact he
  have hσ := (Iso.eq_inv_comp E6).2 he'
  refine ⟨(shriek (canonicalModel j p ι).j).mapIso E6.symm ≪≫ (shriekCompIso ι j).app _ ≪≫
    (shriek j).mapIso ((shriekCompIso g ι).app (const U' (Lam.{0} ℓ ν))).symm, ?_⟩
  rw [hσ, Functor.map_comp]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Category.assoc]
  exact g_chase (shriek ι) (shriek j) _ (shriekCompIso ι j) E6.inv (etaleAug g (Lam.{0} ℓ ν))
    ((shriekCompIso g ι).app (const U' (Lam.{0} ℓ ν)))

private theorem g_iff {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] (F : 𝒞 ⥤ 𝒟) {x y z : 𝒞} (a : x ≅ y)
    (B : y ⟶ z) {t : 𝒟} (M : F.obj z ⟶ t) : IsIso (F.map B ≫ M) ↔ IsIso (F.map (a.hom ≫ B) ≫ M) := by
  rw [F.map_comp, Category.assoc, isIso_comp_left_iff (F.map a.hom)]

set_option backward.isDefEq.respectTransparency.types false in

/-- (Var 3) with $e=0$ for étale maps: the generator trace and the model trace are isomorphisms together -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (d : ℕ) {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of K)) [IsProper p] (hp : LocallyProjective K p) (tr : ∀ {V : Scheme.{0}} (a : V ⟶ U) [Etale a] (ν : ℕ),
      (compactH j (2 * d)).obj ((shriek a).obj (const V (Lam.{0} ℓ ν))) ⟶ Lam.{0} ℓ ν)
    (htrans : ∀ {W V : Scheme.{0}} (a : V ⟶ U) [Etale a] (b : W ⟶ V) [Etale b] (ν : ℕ),
      (compactH j (2 * d)).map (genTransition a b (Lam.{0} ℓ ν)) ≫ tr a ν = tr (b ≫ a) ν)
    (hT : ∀ ⦃W : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι] (D : ChartDatum K d j p ι) (ν : ℕ),
      tr ι ν = chartBaseTrace ℓ hℓ d j p hp ι D ν)
    {W U' : Scheme.{0}} (ι : W ⟶ U) [IsOpenImmersion ι] (D : ChartDatum K d j p ι)
    (hdf : ∀ s : Spec (.of K), topologicalKrullDim ↥((ι ≫ j ≫ p).base ⁻¹' {s}) ≤ d)
    [TopologicalSpace.NoetherianSpace U'] (g : U' ⟶ W) [Etale g] [LocallyQuasiFinite g]
    (m : Model g) [IsFinite m.p] (hm : LocallyProjective K m.p)
    (c' : Model (g ≫ ι ≫ j ≫ p)) (hc' : LocallyProjective K c'.p)
    (a' : Model (g ≫ D.u)) [IsFinite a'.p] (ha' : LocallyProjective K a'.p) (ν : ℕ) :
    IsIso (tr (g ≫ ι) ν) ↔
      IsIso ((modelTraceLevels ℓ hℓ d c' hc' (g ≫ D.u) (by rw [Category.assoc, D.hu]) a' ha').app ν) := by
  haveI : TopologicalSpace.NoetherianSpace W := D.noeth
  haveI : Etale (m.j ≫ m.p) := by rw [m.fac]; infer_instance
  obtain ⟨a, haeq⟩ := g_sheaf ℓ j p ι g m ν
  have hk := modelTraceLevels_comp_finite ℓ hℓ d g m hm (canonicalModel j p ι) hp hdf c' hc' D.u D.hu D.a D.ha
    a' ha' ν
  have htr : tr (g ≫ ι) ν =
      (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology P) (2 * d)).map ((shriek j).map (genTransition ι g (Lam.{0} ℓ ν)) ≫
          (shriekCompIso ι j).inv.app (const W (Lam.{0} ℓ ν))) ≫
        (chartBaseLevels ℓ hℓ d j p hp ι D).app ν := by
    rw [← htrans ι g ν, hT ι D ν, Functor.map_comp, Category.assoc]
    rfl
  rw [hk, isIso_comp_left_iff, isIso_comp_left_iff, isIso_comp_left_iff, haeq, htr]
  exact g_iff _ a _ _

end WeilConjectures.Etale
end

end
