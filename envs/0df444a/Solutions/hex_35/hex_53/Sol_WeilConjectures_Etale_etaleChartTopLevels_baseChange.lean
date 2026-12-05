-- Prove2me | solution 1 for WeilConjectures.Etale.etaleChartTopLevels_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T01:27:41.858095+00:00
-- url     : https://prove2.me/submissions/4f4c2ffa-bd5d-4dcc-9b0f-26f7113f0c46

import Mathlib
import Definitions.hex_f0.hex_38.Def_WeilConjectures_Etale_EtaleChartTopLevelsHeavy
import Theorems.hex_a2.hex_e4.Thm_WeilConjectures_Etale_higherShriekBaseChangeLevels_app
import Theorems.hex_94.hex_37.Thm_WeilConjectures_Etale_higherShriekBaseChange_naturality
import Theorems.hex_b3.hex_6d.Thm_WeilConjectures_Etale_lerayNativeLevelsNatIso_baseChange
import Theorems.hex_ff.hex_2e.Thm_WeilConjectures_Etale_qfTraceConstLevels_baseChange
import Theorems.hex_c4.hex_79.Thm_WeilConjectures_Etale_relativeAffineSpaceTop_baseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.etaleChartTopLevels_baseChange`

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

namespace WeilConjectures.Etale.V4B

private theorem etale_abstract {𝒞 𝒟 ℰ ℱ : Type*} [Category* 𝒞] [Category* 𝒟] [Category* ℰ] [Category* ℱ]
    (V : 𝒞 ⥤ 𝒟) (R : ℰ ⥤ 𝒞) (R' : ℱ ⥤ 𝒟) (W : ℰ ⥤ ℱ) {c0 c3 : 𝒞} {d0 d3 : 𝒟} {x1 x2 : ℰ}
    {y1 y2 : ℱ} {E : c0 ⟶ R.obj x1} {T : x1 ⟶ x2} {σ : R.obj x2 ⟶ c3} {cS : V.obj c3 ⟶ d3}
    {a1 : V.obj (R.obj x1) ⟶ R'.obj (W.obj x1)} {a2 : V.obj (R.obj x2) ⟶ R'.obj (W.obj x2)}
    {La : W.obj x1 ⟶ y1} {cY : W.obj x2 ⟶ y2} {T' : y1 ⟶ y2} {σ' : R'.obj y2 ⟶ d3}
    {Lc : V.obj c0 ⟶ d0} {E' : d0 ⟶ R'.obj y1}
    (hE5 : V.map E ≫ a1 ≫ R'.map La = Lc ≫ E') (hNat : V.map (R.map T) ≫ a2 = a1 ≫ R'.map (W.map T))
    (hB7 : W.map T ≫ cY = La ≫ T') (hT : V.map σ ≫ cS = (a2 ≫ R'.map cY) ≫ σ') :
    V.map (E ≫ R.map T ≫ σ) ≫ cS = Lc ≫ E' ≫ R'.map T' ≫ σ' := by
  rw [V.map_comp, V.map_comp]
  simp only [Category.assoc]
  rw [hT]
  simp only [Category.assoc]
  rw [reassoc_of% hNat, ← R'.map_comp_assoc, hB7, R'.map_comp_assoc, reassoc_of% hE5]

private def degZero (ℓ : ℕ) [Fact ℓ.Prime] {U Y : Scheme.{0}} {u : U ⟶ Y} [Flat u]
    [LocallyOfFinitePresentation u] (a : Model u) [IsFinite a.p] :
    CurveTr.Dsh ℓ U ⋙ higher a 0 ⟶ CurveTr.Dsh ℓ Y :=
  (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst a)

set_option backward.isDefEq.respectTransparency.types false in
private theorem etale_app (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A A' : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A'] (e : ℕ)
    (u : Spec (.of A') ⟶ Spec (.of A)) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (m : Model u) [IsFinite m.p] (hm : LocallyProjective K m.p)
    (C' : Model (Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A')))))
    (hC' : LocallyProjective K C'.p)
    (c : Model (Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A'))) ≫ u))
    (hc : LocallyProjective K c.p)
    [LocallyOfFiniteType (c.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [LocallyOfFiniteType (m.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [IsLocallyNoetherian (Spec (.of A))] [IsLocallyNoetherian (Spec (.of A'))]
    [TopologicalSpace.NoetherianSpace (Spec (.of (MvPolynomial (Fin e) A')))]
    (hfac : c.j ≫ c.p = ((C'.j ≫ C'.p) ≫ m.j) ≫ m.p)
    (hdim₀ : ∀ s : Spec (.of A), topologicalKrullDim ↥((m.j ≫ m.p).base ⁻¹' {s}) ≤ 0)
    (hdim : ∀ y : Spec (.of A'), topologicalKrullDim ↥((C'.j ≫ C'.p).base ⁻¹' {y}) ≤ e)
    (hY : IsUnit (ℓ : Γ(Spec (.of A'), ⊤))) (hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤))) (ν : ℕ) :
    (etaleChartTopLevels ℓ hℓ A A' e u m hm C' hC' c hc).app ν =
      (lerayNativeLevelsNatIso (Spec.map (CommRingCat.ofHom (algebraMap K A))) c.j c.p m.j m.p C'.j C'.p
          hc hm hC' hfac 0 e ℓ hdim₀ hdim hY hS).hom.app ν ≫
        (RfShriek.higher m.j m.p (2 * 0)).map ((relativeAffineSpaceTop ℓ hℓ A' e C' hC').hom.app ν) ≫
          (degZero ℓ m).app ν := by
  have h : etaleChartTopLevels ℓ hℓ A A' e u m hm C' hC' c hc =
      (lerayNativeLevelsNatIso (Spec.map (CommRingCat.ofHom (algebraMap K A))) c.j c.p m.j m.p C'.j C'.p
          hc hm hC' hfac 0 e ℓ hdim₀ hdim hY hS).hom ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (relativeAffineSpaceTop ℓ hℓ A' e C' hC').hom (higher m (2 * 0)) ≫
        degZero ℓ m := rfl
  rw [h]
  simp only [NatTrans.comp_app, Functor.associator_inv_app, Functor.whiskerRight_app, Category.id_comp]

end WeilConjectures.Etale.V4B

namespace WeilConjectures.Etale

open V4B

set_option backward.isDefEq.respectTransparency.types false in

/-- (Var 2) of the étale side of (2.9.3), before fixing the model -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {A A' B B' : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A']
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    [CommRing B'] [Algebra K B'] [Algebra.FiniteType K B']
    (φ : A →ₐ[K] B) (φ' : A' →ₐ[K] B') (e : ℕ)
    (u : Spec (.of A') ⟶ Spec (.of A)) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (m : Model u) [IsFinite m.p] (hm : LocallyProjective K m.p)
    (C' : Model (Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A')))))
    (hC' : LocallyProjective K C'.p)
    (c : Model (Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A'))) ≫ u))
    (hc : LocallyProjective K c.p)
    (uB : Spec (.of B') ⟶ Spec (.of B)) [Flat uB] [LocallyOfFinitePresentation uB] [LocallyQuasiFinite uB]
    (mB : Model uB) [IsFinite mB.p] (hmB : LocallyProjective K mB.p)
    (CB : Model (Spec.map (CommRingCat.ofHom (algebraMap B' (MvPolynomial (Fin e) B')))))
    (hCB : LocallyProjective K CB.p)
    (cB : Model (Spec.map (CommRingCat.ofHom (algebraMap B' (MvPolynomial (Fin e) B'))) ≫ uB))
    (hcB : LocallyProjective K cB.p)
    {vQ : mB.P ⟶ m.P} {vPC : CB.P ⟶ C'.P} {vPc : cB.P ⟶ c.P}
    (hK : IsPullback (Spec.map (CommRingCat.ofHom φ'.toRingHom)) mB.j m.j vQ)
    (hQ : IsPullback vQ mB.p m.p (Spec.map (CommRingCat.ofHom φ.toRingHom)))
    (hJC : IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) φ'.toRingHom)))
      CB.j C'.j vPC)
    (hPC : IsPullback vPC CB.p C'.p (Spec.map (CommRingCat.ofHom φ'.toRingHom)))
    (hJc : IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) φ'.toRingHom)))
      cB.j c.j vPc)
    (hPc : IsPullback vPc cB.p c.p (Spec.map (CommRingCat.ofHom φ.toRingHom))) (ν : ℕ) :
    (smallEtalePullback (Spec.map (CommRingCat.ofHom φ.toRingHom))).map
        ((etaleChartTopLevels ℓ hℓ A A' e u m hm C' hC' c hc).app ν) ≫
        (constIso (Spec.map (CommRingCat.ofHom φ.toRingHom)) ((CurveTr.Lseq ℓ).obj ν)).hom =
      (higherShriekBaseChangeLevels ℓ c.j c.p cB.j cB.p hJc hPc (2 * (0 + e))).app ν ≫
        (etaleChartTopLevels ℓ hℓ B B' e uB mB hmB CB hCB cB hcB).app ν := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have : IsNoetherianRing A' := Algebra.FiniteType.isNoetherianRing K A'
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  have : IsNoetherianRing B' := Algebra.FiniteType.isNoetherianRing K B'
  have : IsNoetherianRing (MvPolynomial (Fin e) A') := inferInstance
  have : IsNoetherianRing (MvPolynomial (Fin e) B') := inferInstance
  have hw : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hwB : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K B))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have : SmoothOfRelativeDimension e (C'.j ≫ C'.p) := C'.fac.symm ▸ relativePolynomial_smooth A' e
  have : SmoothOfRelativeDimension e (CB.j ≫ CB.p) := CB.fac.symm ▸ relativePolynomial_smooth B' e
  have hfin : LocallyQuasiFinite (m.j ≫ m.p) := m.fac.symm ▸ inferInstanceAs (LocallyQuasiFinite u)
  have hfinB : LocallyQuasiFinite (mB.j ≫ mB.p) := mB.fac.symm ▸ inferInstanceAs (LocallyQuasiFinite uB)
  have hdim₀ (s : Spec (.of A)) : topologicalKrullDim ↥((m.j ≫ m.p).base ⁻¹' {s}) ≤ 0 := by
    have hdis := (m.j ≫ m.p).isDiscrete_preimage_singleton s
    have : DiscreteTopology ↥((m.j ≫ m.p).base ⁻¹' {s}) := isDiscrete_iff_discreteTopology.mp hdis
    exact topologicalKrullDim_zero_of_discreteTopology _
  have hdim₀B (s : Spec (.of B)) : topologicalKrullDim ↥((mB.j ≫ mB.p).base ⁻¹' {s}) ≤ 0 := by
    have hdis := (mB.j ≫ mB.p).isDiscrete_preimage_singleton s
    have : DiscreteTopology ↥((mB.j ≫ mB.p).base ⁻¹' {s}) := isDiscrete_iff_discreteTopology.mp hdis
    exact topologicalKrullDim_zero_of_discreteTopology _
  have hdim (y : Spec (.of A')) : topologicalKrullDim ↥((C'.j ≫ C'.p).base ⁻¹' {y}) ≤ e :=
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le (C'.j ≫ C'.p) e y
  have hdimB (y : Spec (.of B')) : topologicalKrullDim ↥((CB.j ≫ CB.p).base ⁻¹' {y}) ≤ e :=
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le (CB.j ≫ CB.p) e y
  have hfac : c.j ≫ c.p = ((C'.j ≫ C'.p) ≫ m.j) ≫ m.p := by
    rw [c.fac, C'.fac, Category.assoc, m.fac]
  have hfacB : cB.j ≫ cB.p = ((CB.j ≫ CB.p) ≫ mB.j) ≫ mB.p := by
    rw [cB.fac, CB.fac, Category.assoc, mB.fac]
  have hY : IsUnit (ℓ : Γ(Spec (.of A'), ⊤)) :=
    isUnit_natCast (u ≫ Spec.map (CommRingCat.ofHom (algebraMap K A))) ℓ hℓ
  have hYB : IsUnit (ℓ : Γ(Spec (.of B'), ⊤)) :=
    isUnit_natCast (uB ≫ Spec.map (CommRingCat.ofHom (algebraMap K B))) ℓ hℓ
  have hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤)) :=
    isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K A))) ℓ hℓ
  have hSB : IsUnit (ℓ : Γ(Spec (.of B), ⊤)) :=
    isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K B))) ℓ hℓ
  have hE5 := lerayNativeLevelsNatIso_baseChange
    (Spec.map (CommRingCat.ofHom (algebraMap K A))) (Spec.map (CommRingCat.ofHom (algebraMap K B)))
    hc hm hC' hfac hcB hmB hCB hfacB hJc hPc hK hQ hJC hPC 0 e ℓ
    hdim₀ hdim₀B hdim hdimB hY hYB hS hSB _ rfl _ rfl ν
  have hNat := higherShriekBaseChange_naturality m.j m.p mB.j mB.p hK hQ (2 * 0)
    ((relativeAffineSpaceTop ℓ hℓ A' e C' hC').hom.app ν)
  have hB7 := relativeAffineSpaceTop_baseChange ℓ hℓ φ' e C' hC' CB hCB hJC hPC ν
  have hT := qfTraceConstLevels_baseChange ℓ m mB hK hQ ν
  rw [higherShriekBaseChangeLevels_app] at hT
  rw [etale_app ℓ hℓ A A' e u m hm C' hC' c hc hfac hdim₀ hdim hY hS ν,
    etale_app ℓ hℓ B B' e uB mB hmB CB hCB cB hcB hfacB hdim₀B hdimB hYB hSB ν]
  exact etale_abstract (smallEtalePullback (Spec.map (CommRingCat.ofHom φ.toRingHom)))
    (RfShriek.higher m.j m.p (2 * 0)) (RfShriek.higher mB.j mB.p (2 * 0))
    (smallEtalePullback (Spec.map (CommRingCat.ofHom φ'.toRingHom))) hE5 hNat hB7 hT

end WeilConjectures.Etale
end

end
