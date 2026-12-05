-- Prove2me | solution 1 for WeilConjectures.Etale.affineLineChartTrace_baseChange_conj
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T01:27:34.192068+00:00
-- url     : https://prove2.me/submissions/ebafe3cb-dd1b-44eb-acb9-c7d84b934fbe

import Mathlib
import Theorems.hex_5f.hex_5f.Thm_WeilConjectures_Etale_affineLineChartTrace_baseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.affineLineChartTrace_baseChange_conj`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib
open WeilConjectures.Etale.TorsionColim (zmodAb)

namespace WeilConjectures.Etale

set_option Elab.async false

variable (ℓ : ℕ) [Fact ℓ.Prime]
variable {U P Y U' P' Y' : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
  [IsOpenImmersion j] [IsOpenImmersion j'] {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
  (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)

private theorem levels_app (q ν : ℕ) :
    (higherShriekBaseChangeLevels ℓ j p j' p' hJ hP q).app ν =
      (higherShriekBaseChange j p j' p' hJ hP q).app ((WeilConjectures.PoincareDuality.CurveTr.Dsh ℓ U).obj ν) ≫
        (RfShriek.higher j' p' q).map
          ((smallEtalePullbackConstantIso u).hom.app ((WeilConjectures.PoincareDuality.CurveTr.Lseq ℓ).obj ν) :
            (smallEtalePullback u).obj ((WeilConjectures.PoincareDuality.CurveTr.Dsh ℓ U).obj ν) ⟶
              (WeilConjectures.PoincareDuality.CurveTr.Dsh ℓ U').obj ν) := by
  have h0 : (higherShriekBaseChangeLevels ℓ j p j' p' hJ hP q).app ν =
      (higherShriekBaseChange j p j' p' hJ hP q).app ((WeilConjectures.PoincareDuality.CurveTr.Dsh ℓ U).obj ν) ≫
        (RfShriek.higher j' p' q).map
          ((smallEtalePullbackConstantIso u).hom.app ((WeilConjectures.PoincareDuality.CurveTr.Lseq ℓ).obj ν)) := by
    simp [higherShriekBaseChangeLevels]
  exact h0

private theorem abs_hT {C D E F : Type*} [Category C] [Category D] [Category E] [Category F]
    (RB : C ⥤ D) (σs : D ⥤ E) (vs : C ⥤ F) (R' : F ⥤ E) (κ : RB ⋙ σs ⟶ vs ⋙ R')
    {G0 G1 : C} (ε : G0 ⟶ G1) {H0 H1 : F} (c0 : vs.obj G0 ⟶ H0) (c1 : vs.obj G1 ⟶ H1) (ε' : H0 ⟶ H1)
    (hc : vs.map ε ≫ c1 = c0 ≫ ε')
    {Z1 Z0 : D} {Z1' Z0' : E} (aB : RB.obj G1 ⟶ Z1) (al : R'.obj H1 ⟶ Z1') (d1 : σs.obj Z1 ⟶ Z1')
    (d0 : σs.obj Z0 ⟶ Z0') (δ : Z1 ⟶ Z0) (δ' : Z1' ⟶ Z0') (hd : σs.map δ ≫ d0 = d1 ≫ δ')
    (h : σs.map aB ≫ d1 = (κ.app G1 ≫ R'.map c1) ≫ al) :
    σs.map (RB.map ε ≫ aB ≫ δ) ≫ d0 = κ.app G0 ≫ R'.map c0 ≫ (R'.map ε' ≫ al ≫ δ') := by
  have hn : (RB ⋙ σs).map ε ≫ κ.app G1 = κ.app G0 ≫ (vs ⋙ R').map ε := κ.naturality ε
  simp only [Functor.comp_map] at hn
  simp only [Functor.map_comp, Category.assoc, hd]
  rw [reassoc_of% h, reassoc_of% hn, ← R'.map_comp_assoc, hc, R'.map_comp_assoc]

open WeilConjectures.PoincareDuality.CurveTr (Dsh Lseq) in
set_option backward.isDefEq.respectTransparency.types false in

/-- Base change of the chart trace, conjugated by a coefficient identification -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K] [PerfectField K]
    (hℓ : (ℓ : K) ≠ 0) {A A' : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A'] (φ : A →+* A')
    {X X' : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace X']
    (u : X ⟶ Spec (.of (Polynomial A))) [Flat u] [LocallyOfFinitePresentation u]
    (c : Model u) [IsFinite c.p]
    (cf : Model (u ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A))))
    (hf : LocallyProjective K cf.p)
    (u' : X' ⟶ Spec (.of (Polynomial A'))) [Flat u'] [LocallyOfFinitePresentation u']
    (c' : Model u') [IsFinite c'.p]
    (cf' : Model (u' ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A' →+* Polynomial A'))))
    (hf' : LocallyProjective K cf'.p)
    {vX : X' ⟶ X} {vPc : c'.P ⟶ c.P} {vPf : cf'.P ⟶ cf.P}
    {g' : P1 A' ⟶ P1 A} {uA : Spec (.of (Polynomial A')) ⟶ Spec (.of (Polynomial A))}
    (hJc : IsPullback vX c'.j c.j vPc) (hPc : IsPullback vPc c'.p c.p uA)
    (hJ : IsPullback uA (P1.ιU A') (P1.ιU A) g')
    (hP : IsPullback g' (P1.π A') (P1.π A) (Spec.map (CommRingCat.ofHom φ)))
    (hJf : IsPullback vX cf'.j cf.j vPf)
    (hPf : IsPullback vPf cf'.p cf.p (Spec.map (CommRingCat.ofHom φ)))
    (ν : ℕ) {ζ : A} {ζ' : A'} (hζ : ζ ^ (ℓ ^ (ν + 1)) = 1)
    (hu : ∀ k : ℕ, 0 < k → k < ℓ ^ (ν + 1) → IsUnit (ζ ^ k - 1))
    (hζ' : ζ' ^ (ℓ ^ (ν + 1)) = 1)
    (hu' : ∀ k : ℕ, 0 < k → k < ℓ ^ (ν + 1) → IsUnit (ζ' ^ k - 1))
    (hroot : φ ζ = ζ') (E : zmodAb.{0} (ℓ ^ (ν + 1)) ≅ (Lseq ℓ).obj ν) :
    (smallEtalePullback (Spec.map (CommRingCat.ofHom φ))).map
        ((RfShriek.higher cf.j cf.p 2).map
            ((constantSheaf (smallEtaleSiteTopology X) Ab.{1}).map E.hom :
              const X (zmodAb (ℓ ^ (ν + 1))) ⟶ (Dsh ℓ X).obj ν) ≫
          affineLineChartTrace ℓ K hℓ A u c cf hf ν hζ hu ≫
          ((constantSheaf (smallEtaleSiteTopology (Spec (.of A))) Ab.{1}).map E.inv :
            constZN (Spec (.of A)) (ℓ ^ (ν + 1)) ⟶ const (Spec (.of A)) (zmodAb (ℓ ^ (ν + 1))))) ≫
        (constIso (Spec.map (CommRingCat.ofHom φ)) (zmodAb (ℓ ^ (ν + 1)))).hom =
      (higherShriekBaseChange cf.j cf.p cf'.j cf'.p hJf hPf 2).app (const X (zmodAb (ℓ ^ (ν + 1)))) ≫
        (RfShriek.higher cf'.j cf'.p 2).map (constIso vX (zmodAb (ℓ ^ (ν + 1)))).hom ≫
        ((RfShriek.higher cf'.j cf'.p 2).map
            ((constantSheaf (smallEtaleSiteTopology X') Ab.{1}).map E.hom :
              const X' (zmodAb (ℓ ^ (ν + 1))) ⟶ (Dsh ℓ X').obj ν) ≫
          affineLineChartTrace ℓ K hℓ A' u' c' cf' hf' ν hζ' hu' ≫
          ((constantSheaf (smallEtaleSiteTopology (Spec (.of A'))) Ab.{1}).map E.inv :
            constZN (Spec (.of A')) (ℓ ^ (ν + 1)) ⟶ const (Spec (.of A')) (zmodAb (ℓ ^ (ν + 1))))) := by
  have h := affineLineChartTrace_baseChange ℓ K hℓ φ u c cf hf u' c' cf' hf' hJc hPc hJ hP hJf hPf
    ν hζ hu hζ' hu' hroot
  rw [levels_app] at h
  have hd' : (smallEtalePullback (Spec.map (CommRingCat.ofHom φ))).map
        ((constantSheaf (smallEtaleSiteTopology (Spec (.of A))) Ab.{1}).map E.inv :
          constZN (Spec (.of A)) (ℓ ^ (ν + 1)) ⟶ const (Spec (.of A)) (zmodAb (ℓ ^ (ν + 1)))) ≫
        (constIso (Spec.map (CommRingCat.ofHom φ)) (zmodAb (ℓ ^ (ν + 1)))).hom =
      (constIso (Spec.map (CommRingCat.ofHom φ)) ((Lseq ℓ).obj ν)).hom ≫
        ((constantSheaf (smallEtaleSiteTopology (Spec (.of A'))) Ab.{1}).map E.inv :
          constZN (Spec (.of A')) (ℓ ^ (ν + 1)) ⟶ const (Spec (.of A')) (zmodAb (ℓ ^ (ν + 1)))) :=
    (smallEtalePullbackConstantIso (Spec.map (CommRingCat.ofHom φ))).hom.naturality E.inv
  have hc' : (smallEtalePullback vX).map
        ((constantSheaf (smallEtaleSiteTopology X) Ab.{1}).map E.hom :
          const X (zmodAb (ℓ ^ (ν + 1))) ⟶ (Dsh ℓ X).obj ν) ≫
        ((smallEtalePullbackConstantIso vX).hom.app ((Lseq ℓ).obj ν) :
          (smallEtalePullback vX).obj ((Dsh ℓ X).obj ν) ⟶ (Dsh ℓ X').obj ν) =
      (constIso vX (zmodAb (ℓ ^ (ν + 1)))).hom ≫
        ((constantSheaf (smallEtaleSiteTopology X') Ab.{1}).map E.hom :
          const X' (zmodAb (ℓ ^ (ν + 1))) ⟶ (Dsh ℓ X').obj ν) :=
    (smallEtalePullbackConstantIso vX).hom.naturality E.hom
  exact abs_hT (RB := RfShriek.higher cf.j cf.p 2) (σs := smallEtalePullback (Spec.map (CommRingCat.ofHom φ)))
    (vs := smallEtalePullback vX) (R' := RfShriek.higher cf'.j cf'.p 2)
    (G0 := const X (zmodAb (ℓ ^ (ν + 1)))) (G1 := (Dsh ℓ X).obj ν)
    (H0 := const X' (zmodAb (ℓ ^ (ν + 1)))) (H1 := (Dsh ℓ X').obj ν)
    (Z1 := constZN (Spec (.of A)) (ℓ ^ (ν + 1))) (Z0 := const (Spec (.of A)) (zmodAb (ℓ ^ (ν + 1))))
    (Z1' := constZN (Spec (.of A')) (ℓ ^ (ν + 1))) (Z0' := const (Spec (.of A')) (zmodAb (ℓ ^ (ν + 1))))
    (hc := hc') (hd := hd') (h := h)

end WeilConjectures.Etale
end

end
