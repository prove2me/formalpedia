-- Prove2me | solution 1 for WeilConjectures.Etale.finiteChartCorner_heq_lerayShriekCorner
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T00:10:04.43249+00:00
-- url     : https://prove2.me/submissions/2bbb57f7-ee96-40a7-a1fd-2a1bc572f1a9

import Mathlib
import Definitions.hex_20.hex_a7.Def_WeilConjectures_Etale_KcNatHyp
import Definitions.hex_40.hex_58.Def_WeilConjectures_Etale_FiniteChartCornerHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finiteChartCorner_heq_lerayShriekCorner`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.Etale.TorsionColim
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

set_option backward.isDefEq.respectTransparency.types false in

private theorem kc_deg (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [PerfectField K] {X Y S P Q M : Scheme.{0}}
    (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [IsLocallyNoetherian S]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) (d d' : ℕ) (e : d' = d)
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ ((d : ℕ) : WithBot ℕ∞))
    (hd' : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ ((d' : ℕ) : WithBot ℕ∞))
    (hS : IsUnit (ℓ : Γ(S, ⊤)))
    [∀ x, ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ X ⋙ DerivedCategory.Plus.singleFunctor _ 0).obj x)).IsLE
      ((2 * 0 : ℕ) : ℤ)]
    {V : Type*} [Category V] (E : SmallEtaleAbelianSheaf S ⥤ V) (ν : ℕ) :
    HEq (E.map ((lerayShriekCorner w j p k q i r hp hq hr h d 0 ℓ hd hS (CurveTr.Dsh ℓ X)
        (constantLevelComplex_isLevel ℓ X) (fun x y => constantLevelShriek_isPrimary ℓ i r x y)).hom.app ν))
      (E.map ((lerayShriekCorner w j p k q i r hp hq hr h d' 0 ℓ hd' hS (CurveTr.Dsh ℓ X)
        (constantLevelComplex_isLevel ℓ X) (fun x y => constantLevelShriek_isPrimary ℓ i r x y)).hom.app ν)) := by

  subst e
  rfl

private theorem heq_map_app_of_heq {C D V : Type*} [Category C] [Category D] [Category V] {F G F' G' : C ⥤ D}
    (hF : F = F') (hG : G = G') {α : F ≅ G} {β : F' ≅ G'} (h : HEq α β) (E : D ⥤ V) (ν : C) :
    HEq (E.map (α.hom.app ν)) (E.map (β.hom.app ν)) := by
  subst hF hG
  cases h
  rfl

set_option backward.isDefEq.respectTransparency.types false in

/-- The finite chart corner is the Leray corner, variable form -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (d : ℕ)
    {X X' : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace X']
    (b : X' ⟶ X) [Flat b] [LocallyOfFinitePresentation b] [LocallyQuasiFinite b]
    (m : Model b) [IsFinite m.p] (hm : LocallyProjective K m.p)
    {f : X ⟶ Spec (.of A)} (c : Model f) (hc : LocallyProjective K c.p)
    (hdf : ∀ s : Spec (.of A), topologicalKrullDim ↥(f.base ⁻¹' {s}) ≤ d)
    {f' : X' ⟶ Spec (.of A)} (hf' : b ≫ f = f') (c' : Model f') (hc' : LocallyProjective K c'.p)
    (w : Spec (.of A) ⟶ Spec (.of K)) (hw : w = specAlgebraMap K A)
    (P Q M : Scheme.{0}) (hP : P = c'.P) (hQ : Q = c.P) (hM : M = m.P)
    (j : X' ⟶ P) (hj : HEq j c'.j) (p : P ⟶ Spec (.of A)) (hpe : HEq p c'.p)
    (k : X ⟶ Q) (hk : HEq k c.j) (q : Q ⟶ Spec (.of A)) (hqe : HEq q c.p)
    (i : X' ⟶ M) (hi : HEq i m.j) (r : M ⟶ X) (hre : HEq r m.p)
    [IsOpenImmersion j] [IsProper p] [IsOpenImmersion k] [IsProper q] [IsOpenImmersion i] [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)] [IsLocallyNoetherian (Spec (.of A))]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q)
    (hd : ∀ s : Spec (.of A), topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ ((d : ℕ) : WithBot ℕ∞))
    (hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤)))
    [∀ x, ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ X' ⋙ DerivedCategory.Plus.singleFunctor _ 0).obj x)).IsLE
      ((2 * 0 : ℕ) : ℤ)]
    {V : Type*} [Category V] (E : SmallEtaleAbelianSheaf (Spec (.of A)) ⥤ V) (ν : ℕ) :
    HEq (E.map ((lerayShriekCorner w j p k q i r hp hq hr h d 0 ℓ hd hS (CurveTr.Dsh ℓ X')
        (constantLevelComplex_isLevel ℓ X') (fun x y => constantLevelShriek_isPrimary ℓ i r x y)).hom.app ν))
      (E.map ((finiteChartCorner ℓ hℓ A d b m hm c hc hdf hf' c' hc').hom.app ν)) := by
  subst hw hP hQ hM
  obtain rfl := eq_of_heq hj
  obtain rfl := eq_of_heq hpe
  obtain rfl := eq_of_heq hk
  obtain rfl := eq_of_heq hqe
  obtain rfl := eq_of_heq hi
  obtain rfl := eq_of_heq hre
  exact HEq.trans (kc_deg ℓ (specAlgebraMap K A) c'.j c'.p c.j c.p m.j m.p hp hq hr h d (d + 0) (Nat.add_zero d) hd hd hS E ν)
    (heq_map_app_of_heq (by rfl) (by rfl) (by unfold finiteChartCorner specAlgebraMap; dsimp only; exact HEq.rfl) E ν)

end WeilConjectures.Etale
end

end
