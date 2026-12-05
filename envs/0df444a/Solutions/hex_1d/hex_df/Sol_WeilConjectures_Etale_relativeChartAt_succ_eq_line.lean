-- Prove2me | solution 1 for WeilConjectures.Etale.relativeChartAt_succ_eq_line
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T07:14:46.314552+00:00
-- url     : https://prove2.me/submissions/a15fbb83-1d4f-4e66-824a-ccf80b97ec0b

import Mathlib
import Definitions.hex_6b.hex_98.Def_WeilConjectures_Etale_ChartLineAtHeavy
import Definitions.hex_56.hex_f5.Def_WeilConjectures_Etale_RelativeChartAtHeavy
import Theorems.hex_2c.hex_e5.Thm_WeilConjectures_Etale_relativeChartTopLevels_succ_eq_line

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeChartAt_succ_eq_line`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- The chart trace in dimension $n+1$ factors through the line trace (indexed form) -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (n : ℕ)
    {X : Scheme.{0}} (u : X ⟶ Spec (.of (MvPolynomial (Fin (n + 1)) A)))
    [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [TopologicalSpace.NoetherianSpace X]
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin (n + 1)) A))))) (hC : LocallyProjective K C.p)
    {f : X ⟶ Spec (.of A)} (hf : u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin (n + 1)) A))) = f) (c : Model f) (hc : LocallyProjective K c.p)
    [IsFinite (a.p ≫ (relativePolynomialSuccIso A n).inv)] (ha' : LocallyProjective K (a.p ≫ (relativePolynomialSuccIso A n).inv))
    {x : X ⟶ Spec (.of (MvPolynomial (Fin n) A))} (hx : (u ≫ (relativePolynomialSuccIso A n).inv) ≫ ((P1.ιU (MvPolynomial (Fin n) A)) ≫ (P1.π (MvPolynomial (Fin n) A))) = x)
    (cx : Model x) (hcx : LocallyProjective K cx.p)
    [IsLocallyNoetherian (Spec (.of A))] [LocallyOfFiniteType (c.p ≫ (Spec.map (CommRingCat.ofHom (algebraMap K A))))]
    [LocallyOfFiniteType ((relativePolynomialModel K A n).p ≫ (Spec.map (CommRingCat.ofHom (algebraMap K A))))]
    (h₃ : c.j ≫ c.p = ((cx.j ≫ cx.p) ≫ (relativePolynomialModel K A n).j) ≫ (relativePolynomialModel K A n).p)
    (hdD : ∀ s : Spec (.of A), topologicalKrullDim ↥(((relativePolynomialModel K A n).j ≫ (relativePolynomialModel K A n).p).base ⁻¹' {s}) ≤ n)
    (hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤)))
    [∀ x, ((lerayShriekAb cx.j cx.p).obj ((CurveTr.Dsh ℓ X ⋙ Sp _ 0).obj x)).IsLE ((2 * 1 : ℕ) : ℤ)] :
    relativeChartAt ℓ hℓ A (n + 1) u a ha C hC hf c hc =
      (lerayShriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K A))) c.j c.p (relativePolynomialModel K A n).j (relativePolynomialModel K A n).p cx.j cx.p hc (relativePolynomialModel_locallyProjective K A n) hcx h₃ n 1 ℓ hdD hS
          (CurveTr.Dsh ℓ X) (constantLevelComplex_isLevel ℓ X)
          (fun x a => constantLevelShriek_isPrimary ℓ cx.j cx.p x a)).hom ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (chartLineAt ℓ hℓ (MvPolynomial (Fin n) A) (u ≫ (relativePolynomialSuccIso A n).inv) (⟨a.P, a.j, a.p ≫ (relativePolynomialSuccIso A n).inv, by rw [← Category.assoc, a.fac]⟩ : Model (u ≫ (relativePolynomialSuccIso A n).inv)) ha' hx cx hcx)
          (RfShriek.higher (relativePolynomialModel K A n).j (relativePolynomialModel K A n).p (2 * n)) ≫
        (relativeAffineSpaceTop ℓ hℓ A n (relativePolynomialModel K A n) (relativePolynomialModel_locallyProjective K A n)).hom := by
  subst hf hx
  exact relativeChartTopLevels_succ_eq_line ℓ hℓ A n u a ha C hC c hc ha' cx hcx h₃ hdD hS

end WeilConjectures.Etale
end

end
