-- Prove2me | solution 1 for WeilConjectures.Etale.relativeChartAt_firstCoord
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T00:04:23.530219+00:00
-- url     : https://prove2.me/submissions/ca5161e4-d0ff-4499-b163-79c84dde6ac0

import Mathlib
import Definitions.hex_3a.hex_20.Def_WeilConjectures_PoincareDuality_FundSuccProjective
import Theorems.hex_a2.hex_4f.Thm_WeilConjectures_Etale_chartLineAt_indep
import Theorems.hex_5a.hex_02.Thm_WeilConjectures_Etale_exists_compositeModel
import Theorems.hex_77.hex_7e.Thm_WeilConjectures_Etale_finiteFirst_isLE_total
import Theorems.hex_1d.hex_df.Thm_WeilConjectures_Etale_relativeChartAt_succ_eq_line

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeChartAt_firstCoord`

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

/-- The chart trace does not change when only the first coordinate of the chart changes -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (n : ℕ)
    {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (u v : X ⟶ Spec (.of (MvPolynomial (Fin (n + 1)) A)))
    [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [Flat v] [LocallyOfFinitePresentation v] [LocallyQuasiFinite v]
    {x : X ⟶ Spec (.of (MvPolynomial (Fin n) A))} (hux : (u ≫ (relativePolynomialSuccIso A n).inv) ≫ (P1.ιU (MvPolynomial (Fin n) A) ≫ P1.π (MvPolynomial (Fin n) A)) = x) (hvx : (v ≫ (relativePolynomialSuccIso A n).inv) ≫ (P1.ιU (MvPolynomial (Fin n) A) ≫ P1.π (MvPolynomial (Fin n) A)) = x)
    (au : Model u) [IsFinite au.p] (hau : LocallyProjective K au.p)
    (av : Model v) [IsFinite av.p] (hav : LocallyProjective K av.p)
    (C C' : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin (n + 1)) A))))) (hC : LocallyProjective K C.p) (hC' : LocallyProjective K C'.p)
    {f : X ⟶ Spec (.of A)} (hfu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin (n + 1)) A))) = f) (hfv : v ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin (n + 1)) A))) = f)
    (c : Model f) (hc : LocallyProjective K c.p) :
    relativeChartAt ℓ hℓ A (n + 1) u au hau C hC hfu c hc = relativeChartAt ℓ hℓ A (n + 1) v av hav C' hC' hfv c hc := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have : IsLocallyNoetherian (Spec (.of A)) := inferInstanceAs (IsLocallyNoetherian (Spec (.of A)))
  have : IsNoetherianRing (MvPolynomial (Fin n) A) := inferInstance
  have : IsLocallyNoetherian (Spec (.of (MvPolynomial (Fin n) A))) := inferInstanceAs (IsLocallyNoetherian (Spec (.of (MvPolynomial (Fin n) A))))
  have hW : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hWB : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) A)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have : LocallyOfFiniteType (c.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A))) := inferInstance
  have : LocallyOfFiniteType ((relativePolynomialModel K A n).p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A))) := inferInstance

  have hx : x ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin n) A))) = f := by
    have h := relativePolynomialSuccIso_over A n
    rw [← hux, Category.assoc, Category.assoc, ← h, Iso.inv_hom_id_assoc, hfu]
  obtain ⟨cx, hcx, h₃⟩ := exists_compositeModel A n c hc x hx

  have lpfin : ∀ {Z : Scheme.{0}} (p : Z ⟶ Spec (.of (Polynomial (MvPolynomial (Fin n) A)))) [IsFinite p], LocallyProjective K p := by
    intro Z p _
    have : IsNoetherianRing (Polynomial (MvPolynomial (Fin n) A)) := inferInstance
    have : IsIso (WeilConjectures.TraceFormula.Additivity.PN.toSpec (Polynomial (MvPolynomial (Fin n) A)) 0) := by
      rw [WeilConjectures.TraceFormula.Additivity.PN.toSpec_eq_π]; infer_instance
    let e := inv (WeilConjectures.TraceFormula.Additivity.PN.toSpec (Polynomial (MvPolynomial (Fin n) A)) 0)
    have : IsProper (p ≫ 𝟙 _) := by rw [Category.comp_id]; infer_instance
    obtain ⟨m, ιZ, hZ, hZπ⟩ := WeilConjectures.PoincareDuality.FundSucc.exists_closedImmersion_PN_of_finite
      (𝟙 (Spec (.of (Polynomial (MvPolynomial (Fin n) A))))) p 0 e (by simp [e])
    have : IsClosedImmersion ιZ := hZ
    exact WeilConjectures.PoincareDuality.FundSucc.locallyProjective_of_closedImmersion K (Polynomial (MvPolynomial (Fin n) A))
      p m ιZ (by rw [hZπ, Category.comp_id])
  have ha'u : LocallyProjective K (au.p ≫ (relativePolynomialSuccIso A n).inv) := lpfin _
  have ha'v : LocallyProjective K (av.p ≫ (relativePolynomialSuccIso A n).inv) := lpfin _

  have hr₂ : LocallyProjective K (P1.π (MvPolynomial (Fin n) A)) := by
    simpa only [Iso.refl_hom, Category.comp_id] using
      WeilConjectures.TraceFormula.Glue.locallyProjective_P1_π_comp K (MvPolynomial (Fin n) A) (Iso.refl (Spec (.of (MvPolynomial (Fin n) A))))
  have : SmoothOfRelativeDimension 1 (P1.ιU (MvPolynomial (Fin n) A) ≫ P1.π (MvPolynomial (Fin n) A)) := by
    simpa only [Nat.zero_add] using (inferInstance : SmoothOfRelativeDimension (0 + 1) (P1.ιU (MvPolynomial (Fin n) A) ≫ P1.π (MvPolynomial (Fin n) A)))
  have he (s : Spec (.of (MvPolynomial (Fin n) A))) : topologicalKrullDim ↥((P1.ιU (MvPolynomial (Fin n) A) ≫ P1.π (MvPolynomial (Fin n) A)).base ⁻¹' {s}) ≤ ((1 : ℕ) : WithBot ℕ∞) :=
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le _ 1 s
  have hEu : IsUnit (ℓ : Γ(Spec (.of (MvPolynomial (Fin n) A)), ⊤)) := isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) A)))) ℓ hℓ
  have : LocallyOfFiniteType (cx.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) A)))) := inferInstance
  have : LocallyOfFiniteType (P1.π (MvPolynomial (Fin n) A) ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) A)))) := inferInstance
  have h₄ : cx.j ≫ cx.p = ((au.j ≫ (au.p ≫ (relativePolynomialSuccIso A n).inv)) ≫ P1.ιU (MvPolynomial (Fin n) A)) ≫ P1.π (MvPolynomial (Fin n) A) := by
    rw [cx.fac, ← hux, ← Category.assoc au.j, au.fac]
    simp only [Category.assoc]
  have : ∀ ν, ((lerayShriekAb cx.j cx.p).obj ((CurveTr.Dsh ℓ X ⋙ Sp _ 0).obj ν)).IsLE ((2 * 1 : ℕ) : ℤ) :=
    fun ν => finiteFirst_isLE_total ℓ (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) A)))) au.j (au.p ≫ (relativePolynomialSuccIso A n).inv) (P1.ιU (MvPolynomial (Fin n) A)) (P1.π (MvPolynomial (Fin n) A)) cx.j cx.p
      ha'u hr₂ hcx h₄ 1 he hEu ν
  have : SmoothOfRelativeDimension n ((relativePolynomialModel K A n).j ≫ (relativePolynomialModel K A n).p) := (relativePolynomialModel K A n).fac.symm ▸ relativePolynomial_smooth A n
  have hdD (s : Spec (.of A)) : topologicalKrullDim ↥(((relativePolynomialModel K A n).j ≫ (relativePolynomialModel K A n).p).base ⁻¹' {s}) ≤ n :=
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le ((relativePolynomialModel K A n).j ≫ (relativePolynomialModel K A n).p) n s
  have hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤)) := isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K A))) ℓ hℓ
  rw [relativeChartAt_succ_eq_line ℓ hℓ A n u au hau C hC hfu c hc ha'u hux cx hcx h₃ hdD hS,
    relativeChartAt_succ_eq_line ℓ hℓ A n v av hav C' hC' hfv c hc ha'v hvx cx hcx h₃ hdD hS,
    chartLineAt_indep ℓ hℓ (MvPolynomial (Fin n) A) (u ≫ (relativePolynomialSuccIso A n).inv) (v ≫ (relativePolynomialSuccIso A n).inv) hux hvx (⟨au.P, au.j, au.p ≫ (relativePolynomialSuccIso A n).inv, by rw [← Category.assoc, au.fac]⟩ : Model (u ≫ (relativePolynomialSuccIso A n).inv)) ha'u (⟨av.P, av.j, av.p ≫ (relativePolynomialSuccIso A n).inv, by rw [← Category.assoc, av.fac]⟩ : Model (v ≫ (relativePolynomialSuccIso A n).inv)) ha'v cx hcx]

end WeilConjectures.Etale
end

end
