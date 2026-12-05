-- Prove2me | solution 1 for WeilConjectures.Etale.relativeChartAt_restrict_of_le
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T07:11:00.161997+00:00
-- url     : https://prove2.me/submissions/f0316944-e805-41f2-b855-2c9f5c8f85a0

import Mathlib
import Theorems.hex_02.hex_c3.Thm_WeilConjectures_Etale_finiteFirst_isLE_first
import Theorems.hex_7f.hex_22.Thm_WeilConjectures_Etale_restriction_chart_compatibility

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeChartAt_restrict_of_le`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.ProjLine WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'

theorem locallyProjective_of_isClosedImmersion (K : Type) [Field K] {X V : Scheme.{0}}
    (g : V ⟶ Spec (.of K)) [LocallyOfFiniteType g] (i : X ⟶ V) [IsClosedImmersion i] :
    LocallyProjective K i := by
  have h := ModEll.PNHc.locallyProjective_of_closed K g 0
    (i ≫ inv (pullback.snd (ProjSpace.π K 0) g))
  rwa [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at h

end WeilConjectures.TraceFormula.Glue
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- Restriction of the chart trace to an open subset, under a bound on fibre dimension -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (d : ℕ)
    {X W : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace W]
    (ι : W ⟶ X) [IsOpenImmersion ι] {f : X ⟶ Spec (.of A)} (c : Model f) (hc : LocallyProjective K c.p)
    (hdf : ∀ s : Spec (.of A), topologicalKrullDim ↥(f.base ⁻¹' {s}) ≤ d)
    {fW : W ⟶ Spec (.of A)} (hfW : ι ≫ f = fW) (ν : ℕ) (cW : Model fW)
    (hcW : cW = ({ P := c.P, j := ι ≫ c.j, p := c.p, fac := by rw [Category.assoc, c.fac, hfW] } : Model fW))
    (hcW' : LocallyProjective K cW.p) :
    ∃ e : (CurveTr.Dsh ℓ W ⋙ higher cW (2 * d)).obj ν ≅
        (RfShriek.higher c.j c.p (2 * d)).obj ((RfShriek.higher ι (𝟙 X) 0).obj ((CurveTr.Dsh ℓ W).obj ν)),
      ∀ (u : X ⟶ Spec (.of (MvPolynomial (Fin d) A)))
        [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
        (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) = f)
        (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
        (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
        (hC : LocallyProjective K C.p)
        (uW : W ⟶ Spec (.of (MvPolynomial (Fin d) A)))
        [Flat uW] [LocallyOfFinitePresentation uW] [LocallyQuasiFinite uW] (huW : ι ≫ u = uW)
        (hufW : uW ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) = fW)
        (aW : Model uW)
        (haW : aW = ({ P := a.P, j := ι ≫ a.j, p := a.p, fac := by rw [Category.assoc, a.fac, huW] } : Model uW))
        [IsFinite aW.p] (haW' : LocallyProjective K aW.p),
        e.hom ≫ (RfShriek.higher c.j c.p (2 * d)).map ((openCounitLevels ℓ ι).app ν) ≫
            (relativeChartAt ℓ hℓ A d u a ha C hC hu c hc).app ν =
          (relativeChartAt ℓ hℓ A d uW aW haW' C hC hufW cW hcW').app ν := by
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  haveI : IsLocallyNoetherian (Spec (.of (MvPolynomial (Fin d) A))) :=
    inferInstanceAs (IsLocallyNoetherian (Spec (.of (MvPolynomial (Fin d) A))))
  haveI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤)) :=
    isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K A))) ℓ hℓ
  have hY : IsUnit (ℓ : Γ(Spec (.of (MvPolynomial (Fin d) A)), ⊤)) :=
    isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K A))) ℓ hℓ
  have hι : LocallyProjective K (𝟙 X) :=
    WeilConjectures.TraceFormula.Glue.locallyProjective_of_isClosedImmersion K
      (c.j ≫ c.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A))) (𝟙 X)
  have hdc : ∀ s : Spec (.of A), topologicalKrullDim ↥((c.j ≫ c.p).base ⁻¹' {s}) ≤ (d + 0 : ℕ) := by
    intro s; rw [c.fac]; exact hdf s
  have h₁ : cW.j ≫ cW.p = ((ι ≫ 𝟙 X) ≫ c.j) ≫ c.p := by
    rw [Category.comp_id, Category.assoc, c.fac, cW.fac, hfW]
  haveI : ∀ x, ((lerayShriekAb ι (𝟙 X)).obj ((CurveTr.Dsh ℓ W ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ) :=
    fun x => finiteFirst_isLE_first ℓ ι (𝟙 X) x
  let E : CurveTr.Dsh ℓ W ⋙ higher cW (2 * d) ≅
      CurveTr.Dsh ℓ W ⋙ RfShriek.higher ι (𝟙 X) 0 ⋙ RfShriek.higher c.j c.p (2 * d) :=
    lerayShriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K A))) cW.j cW.p c.j c.p ι (𝟙 X) hcW' hc hι h₁
      (d + 0) 0 ℓ hdc hS (CurveTr.Dsh ℓ W) (constantLevelComplex_isLevel ℓ W)
      (fun x b => constantLevelShriek_isPrimary ℓ ι (𝟙 X) x b)
  refine ⟨E.app ν, ?_⟩
  exact WeilConjectures.Etale.restriction_chart_compatibility ℓ hℓ A d ι c hc cW hcW' hS hY hι hdc h₁ ν E rfl

end WeilConjectures.Etale
end

end
