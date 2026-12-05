-- Prove2me | solution 1 for WeilConjectures.Etale.etaleChartAt_level_read_of_objIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T13:51:59.732975+00:00
-- url     : https://prove2.me/submissions/347608c0-7e2b-4e7a-ab82-e3a1606c2cf3

import Mathlib
import Definitions.hex_bb.hex_b4.Def_WeilConjectures_Etale_EtaleChartAtHeavy
import Theorems.hex_26.hex_58.Thm_WeilConjectures_Etale_lerayNativeLevelsNatIso_eq_shriekCorner

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.etaleChartAt_level_read_of_objIso`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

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

section D337

attribute [local instance 2000] CommRing.toCommSemiring

set_option backward.isDefEq.respectTransparency.types false in

/-- Level reading of the étale side of a chart over a field -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (e : ℕ)
    (u : Spec (.of K) ⟶ Spec (.of K)) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (m : Model u) [IsFinite m.p] (hm : LocallyProjective K m.p)
    (C' : Model (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin e) K)))))
    (hC' : LocallyProjective K C'.p)
    {f : Spec (.of (MvPolynomial (Fin e) K)) ⟶ Spec (.of K)}
    (hf : Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin e) K))) ≫ u = f)
    (c : Model f) (hc : LocallyProjective K c.p)
    [TopologicalSpace.NoetherianSpace (Spec (.of (MvPolynomial (Fin e) K)))]
    [IsLocallyNoetherian (Spec (.of K))]
    [LocallyOfFiniteType (c.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K K)))]
    [LocallyOfFiniteType (m.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K K)))]
    (hfac : c.j ≫ c.p = ((C'.j ≫ C'.p) ≫ m.j) ≫ m.p)
    (hdm : ∀ s : Spec (.of K), topologicalKrullDim ↥((m.j ≫ m.p).base ⁻¹' {s}) ≤ (0 : ℕ))
    (hdC : ∀ y : Spec (.of K), topologicalKrullDim ↥((C'.j ≫ C'.p).base ⁻¹' {y}) ≤ e)
    (hY : IsUnit (ℓ : Γ(Spec (.of K), ⊤))) (hS : IsUnit (ℓ : Γ(Spec (.of K), ⊤)))
    [∀ x, ((lerayShriekAb C'.j C'.p).obj
      ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) K))) ⋙ Sp _ 0).obj x)).IsLE ((2 * e : ℕ) : ℤ)]
    (ν : ℕ) :
    (etaleChartAt ℓ hℓ K K e u m hm C' hC' hf c hc).app ν =
      eqToHom (by rw [Nat.zero_add]; rfl :
          (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) K))) ⋙ RfShriek.higher c.j c.p (2 * (e + 0))).obj ν =
            (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) K))) ⋙ RfShriek.higher c.j c.p (2 * (0 + e))).obj ν) ≫
        (lerayShriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K K))) c.j c.p m.j m.p C'.j C'.p hc hm hC'
          hfac 0 e ℓ hdm hS (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) K))))
          (constantLevelComplex_isLevel ℓ _)
          (fun x b => constantLevelShriek_isPrimary ℓ C'.j C'.p x b)).hom.app ν ≫
        (Functor.associator (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) K)))) (RfShriek.higher C'.j C'.p (2 * e))
          (RfShriek.higher m.j m.p (2 * 0))).inv.app ν ≫
        (higher m 0).map ((relativeAffineSpaceTop ℓ hℓ K e C' hC').hom.app ν) ≫
        (((Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst m) :
          CurveTr.Dsh ℓ (Spec (.of K)) ⋙ higher m 0 ⟶ CurveTr.Dsh ℓ (Spec (.of K))).app ν) := by
  have h1 : etaleChartAt ℓ hℓ K K e u m hm C' hC' hf c hc =
      eqToHom (by rw [Nat.zero_add]) ≫
        ((lerayNativeLevelsNatIso (Spec.map (CommRingCat.ofHom (algebraMap K K))) c.j c.p m.j m.p C'.j C'.p
            hc hm hC' hfac 0 e ℓ hdm hdC hY hS :
            CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) K))) ⋙ RfShriek.higher c.j c.p (2 * (0 + e)) ≅
              CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) K))) ⋙ higher C' (2 * e) ⋙ higher m (2 * 0)).hom ≫
          (Functor.associator _ _ _).inv ≫
          Functor.whiskerRight (relativeAffineSpaceTop ℓ hℓ K e C' hC').hom (higher m (2 * 0)) ≫
          (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst m)) := rfl
  rw [h1, lerayNativeLevelsNatIso_eq_shriekCorner]
  simp only [NatTrans.comp_app, eqToHom_app, Functor.associator_inv_app, Functor.associator_hom_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Category.id_comp]

end D337

end WeilConjectures.Etale
end

end
