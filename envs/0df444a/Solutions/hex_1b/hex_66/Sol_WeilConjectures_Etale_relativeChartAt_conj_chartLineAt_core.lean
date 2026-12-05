-- Prove2me | solution 1 for WeilConjectures.Etale.relativeChartAt_conj_chartLineAt_core
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T00:04:22.337432+00:00
-- url     : https://prove2.me/submissions/3f22f007-d97e-4449-bb72-2dd15cae9e57

import Mathlib
import Definitions.hex_3a.hex_20.Def_WeilConjectures_PoincareDuality_FundSuccProjective
import Theorems.hex_b0.hex_12.Thm_WeilConjectures_Etale_P1_baseChange_isPullback
import Theorems.hex_aa.hex_5d.Thm_WeilConjectures_Etale_chartLineAt_baseChange
import Theorems.hex_a2.hex_4f.Thm_WeilConjectures_Etale_chartLineAt_indep
import Theorems.hex_77.hex_7e.Thm_WeilConjectures_Etale_finiteFirst_isLE_total
import Theorems.hex_96.hex_db.Thm_WeilConjectures_Etale_higherShriekZero_iso_pullback
import Theorems.hex_63.hex_d5.Thm_WeilConjectures_Etale_isIso_higherShriekBaseChange_of_etale
import Theorems.hex_1d.hex_df.Thm_WeilConjectures_Etale_relativeChartAt_succ_eq_line

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeChartAt_conj_chartLineAt_core`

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

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

namespace WeilConjectures.Etale

private theorem q_lp_comp_iso {K : Type} [Field K] {X' Y Y₀ : Scheme.{0}} (p : X' ⟶ Y) (e : Y ≅ Y₀)
    (w : Y ⟶ Spec (.of K)) [LocallyOfFiniteType (e.inv ≫ w)] (hp : LocallyProjective K p) :
    LocallyProjective K (p ≫ e.hom) := by
  let z : X' ⟶ pullback e.inv p := pullback.lift (p ≫ e.hom) (𝟙 X')
    (by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp])
  haveI : IsIso z := ⟨⟨pullback.snd e.inv p, pullback.lift_snd _ _ _, by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, ← pullback.condition, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]⟩⟩
  have h1 : p ≫ e.hom = z ≫ pullback.fst e.inv p := (pullback.lift_fst _ _ _).symm
  rw [h1]
  exact WeilConjectures.TraceFormula.Glue.locallyProjective_comp_closed z
    (WeilConjectures.TraceFormula.Glue.locallyProjective_pullback_fst e.inv p w hp)

private theorem q_lpfin {K : Type} [Field K] (B : Type) [CommRing B] [Algebra K B] [Algebra.FiniteType K B] [IsNoetherianRing B] {Z : Scheme.{0}}
    (p : Z ⟶ Spec (.of (Polynomial B))) [IsFinite p] : LocallyProjective K p := by
  have : IsIso (WeilConjectures.TraceFormula.Additivity.PN.toSpec (Polynomial B) 0) := by
    rw [WeilConjectures.TraceFormula.Additivity.PN.toSpec_eq_π]; infer_instance
  let e := inv (WeilConjectures.TraceFormula.Additivity.PN.toSpec (Polynomial B) 0)
  have : IsProper (p ≫ 𝟙 _) := by rw [Category.comp_id]; infer_instance
  obtain ⟨m, ιZ, hZ, hZπ⟩ := WeilConjectures.PoincareDuality.FundSucc.exists_closedImmersion_PN_of_finite
    (𝟙 (Spec (.of (Polynomial B)))) p 0 e (by simp [e])
  have : IsClosedImmersion ιZ := hZ
  exact WeilConjectures.PoincareDuality.FundSucc.locallyProjective_of_closedImmersion K (Polynomial B)
    p m ιZ (by rw [hZπ, Category.comp_id])

private theorem q_read {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
    (A : C ⥤ D) (B : D ⥤ E) (H : E ⥤ F) {S : C ⥤ F} {T : C ⥤ E} {W : C ⥤ F}
    (α : S ⟶ A ⋙ B ⋙ H) (Z : A ⋙ B ⟶ T) (δ : T ⋙ H ⟶ W) (ν : C) :
    (α ≫ (Functor.associator A B H).inv ≫ Functor.whiskerRight Z H ≫ δ).app ν =
      α.app ν ≫ H.map (Z.app ν) ≫ δ.app ν := by
  simp

private theorem q_s2 {𝒞 : Type*} [Category* 𝒞] {A B Y Y' Z0 W : 𝒞} {t : A ⟶ W} {e : A ⟶ B}
    {m' : B ⟶ Y} {tp : Y ⟶ W} {n1 : B ≅ Z0} {n2 : Y ≅ Y'} {g : Z0 ⟶ Y'}
    (hT : t = e ≫ m' ≫ tp) (hN : m' ≫ n2.hom = n1.hom ≫ g) : t = e ≫ n1.hom ≫ g ≫ n2.inv ≫ tp := by
  rw [hT, (Iso.eq_comp_inv n2).2 hN]
  simp only [Category.assoc]

private theorem q_s1n {𝒞 𝒴 𝒮 : Type*} [Category* 𝒞] [Category* 𝒴] [Category* 𝒮] (H : 𝒴 ⥤ 𝒮)
    {F G : 𝒞 ⥤ 𝒴} {Z Z' : F ⟶ G} {ν : 𝒞} {A W : 𝒮} {t : A ⟶ W} {e : A ⟶ H.obj (F.obj ν)}
    {tp : H.obj (G.obj ν) ⟶ W} (hT : t = e ≫ H.map (Z.app ν) ≫ tp) (h9 : Z = Z') :
    t = e ≫ H.map (Z'.app ν) ≫ tp := by
  subst h9; exact hT

private theorem q_s3n {𝒞 𝒴 𝒮 : Type*} [Category* 𝒞] [Category* 𝒴] [Category* 𝒮] (Hp : 𝒴 ⥤ 𝒮)
    {F G : 𝒞 ⥤ 𝒴} {Z Zb : F ⟶ G} {ν : 𝒞} {A B Y W W' Z1 : 𝒮} {t : A ⟶ W} {e : A ⟶ B} {tp : Y ⟶ W}
    {n1 : B ≅ Hp.obj (F.obj ν)} {n2 : Y ≅ Hp.obj (G.obj ν)} {ci : Hp.obj (G.obj ν) ≅ W'}
    {b : Hp.obj (F.obj ν) ⟶ Z1} {l : Z1 ⟶ W'}
    (hT : t = e ≫ n1.hom ≫ Hp.map (Z.app ν) ≫ n2.inv ≫ tp) (hG : Hp.map (Zb.app ν) ≫ ci.hom = b ≫ l)
    (hZ : Z = Zb) : t = (e ≫ n1.hom ≫ b) ≫ l ≫ ci.inv ≫ n2.inv ≫ tp := by
  subst hZ
  rw [hT, (Iso.eq_comp_inv ci).2 hG]
  simp only [Category.assoc]

private theorem q_iso {𝒞 : Type*} [Category* 𝒞] {A B C D : 𝒞} {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ D}
    (hf : IsIso f) (hg : IsIso g) (hh : IsIso h) : IsIso (f ≫ g ≫ h) := inferInstance

set_option backward.isDefEq.respectTransparency.types false in

/-- Relative chart trace in dimension $0+1$ conjugate to the line chart trace -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (R : Type) [CommRing R] [Algebra K R] [Algebra.FiniteType K R]
    {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (w : X ⟶ Spec (.of (Polynomial R))) [Flat w] [LocallyOfFinitePresentation w] [LocallyQuasiFinite w]
    (aw : Model w) [IsFinite aw.p] (haw : LocallyProjective K aw.p)
    {x : X ⟶ Spec (.of R)} (hx : w ≫ (P1.ιU R ≫ P1.π R) = x) (c : Model x) (hc : LocallyProjective K c.p)
    (m : ℕ) (hm₀ : m = 0 + 1) (eE : Spec (.of (Polynomial (MvPolynomial (Fin 0) R))) ⟶ Spec (.of (MvPolynomial (Fin m) R)))
    (heE : HEq eE (relativePolynomialSuccIso R 0).hom)
    (u : X ⟶ Spec (.of (MvPolynomial (Fin m) R))) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (hu : u = w ≫ Spec.map (CommRingCat.ofHom
      (Polynomial.mapRingHom (MvPolynomial.isEmptyRingEquiv R (Fin 0)).toRingHom)) ≫
        eE)
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin m) R)))))
    (hC : LocallyProjective K C.p)
    (hf : u ≫ Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin m) R))) = x) (ν : ℕ) :
    ∃ (γ : (CurveTr.Dsh ℓ X ⋙ higher c (2 * m)).obj ν ⟶ (CurveTr.Dsh ℓ X ⋙ higher c (2 * 1)).obj ν)
      (δ : (CurveTr.Dsh ℓ (Spec (.of R))).obj ν ⟶ (CurveTr.Dsh ℓ (Spec (.of R))).obj ν),
      IsIso γ ∧ IsIso δ ∧
        (relativeChartAt ℓ hℓ R m u a ha C hC hf c hc).app ν = γ ≫ (chartLineAt ℓ hℓ R w aw haw hx c hc).app ν ≫ δ := by
  subst hm₀
  obtain rfl := eq_of_heq heE

  haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  haveI : IsLocallyNoetherian (Spec (.of R)) := inferInstanceAs (IsLocallyNoetherian (Spec (.of R)))
  haveI : IsNoetherianRing (MvPolynomial (Fin 0) R) := inferInstance
  haveI : IsLocallyNoetherian (Spec (.of (MvPolynomial (Fin 0) R))) :=
    inferInstanceAs (IsLocallyNoetherian (Spec (.of (MvPolynomial (Fin 0) R))))
  haveI hW : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K R))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  haveI hWB : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 0) R)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  let φ : @AlgHom K (MvPolynomial (Fin 0) R) R _ CommRing.toCommSemiring.toSemiring _ _ _ :=
    { (MvPolynomial.isEmptyRingEquiv R (Fin 0)).toRingHom with
      commutes' := fun k => by
        simp only [MvPolynomial.algebraMap_apply]
        exact MvPolynomial.coeff_zero_C _ }
  let e0 := relativePolynomialZeroIso R
  let vY : Spec (.of (Polynomial R)) ⟶ Spec (.of (Polynomial (MvPolynomial (Fin 0) R))) :=
    Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (MvPolynomial.isEmptyRingEquiv R (Fin 0)).toRingHom))
  haveI : IsIso vY := by
    have : IsIso (CommRingCat.ofHom (Polynomial.mapRingHom (MvPolynomial.isEmptyRingEquiv R (Fin 0)).toRingHom)) :=
      (Polynomial.mapEquiv (MvPolynomial.isEmptyRingEquiv R (Fin 0))).toCommRingCatIso.isIso_hom
    infer_instance
  haveI : IsIso (Spec.map (CommRingCat.ofHom φ.toRingHom)) := (inferInstance : IsIso e0.hom)
  have he0 : e0.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin 0) R))) = 𝟙 _ :=
    relativePolynomialZeroIso_over R
  obtain ⟨g', hJ, hP⟩ := P1_baseChange_isPullback φ.toRingHom

  let x₀ : X ⟶ Spec (.of (MvPolynomial (Fin 0) R)) := x ≫ e0.hom
  let cx : Model x₀ := ⟨c.P, c.j, c.p ≫ e0.hom, by rw [← Category.assoc, c.fac]⟩
  haveI : LocallyOfFiniteType (e0.inv ≫ Spec.map (CommRingCat.ofHom (algebraMap K R))) := inferInstance
  have hcx : LocallyProjective K cx.p := q_lp_comp_iso c.p e0 (Spec.map (CommRingCat.ofHom (algebraMap K R))) hc
  have huw : u ≫ (relativePolynomialSuccIso R 0).inv = w ≫ vY := by rw [hu]; simp [vY]
  have hx₀' : (w ≫ vY) ≫ (P1.ιU (MvPolynomial (Fin 0) R) ≫ P1.π (MvPolynomial (Fin 0) R)) = x₀ := by
    have h1 := hJ.w
    have h2 := hP.w
    simp only [x₀, ← hx, Category.assoc]
    rw [reassoc_of% h1, h2]
    rfl
  have hx₀ : (u ≫ (relativePolynomialSuccIso R 0).inv) ≫ (P1.ιU (MvPolynomial (Fin 0) R) ≫ P1.π (MvPolynomial (Fin 0) R)) = x₀ := by
    rw [huw]; exact hx₀'
  let a₂ : Model (w ≫ vY) := ⟨aw.P, aw.j, aw.p ≫ vY, by rw [← Category.assoc, aw.fac]⟩
  haveI : IsFinite a₂.p := by change IsFinite (aw.p ≫ vY); infer_instance
  have ha₁ : LocallyProjective K (a.p ≫ (relativePolynomialSuccIso R 0).inv) := q_lpfin (MvPolynomial (Fin 0) R) _
  have ha₂ : LocallyProjective K a₂.p := q_lpfin (MvPolynomial (Fin 0) R) _

  have hr₂ : LocallyProjective K (P1.π (MvPolynomial (Fin 0) R)) := by
    simpa only [Iso.refl_hom, Category.comp_id] using
      WeilConjectures.TraceFormula.Glue.locallyProjective_P1_π_comp K (MvPolynomial (Fin 0) R)
        (Iso.refl (Spec (.of (MvPolynomial (Fin 0) R))))
  haveI : SmoothOfRelativeDimension 1 (P1.ιU (MvPolynomial (Fin 0) R) ≫ P1.π (MvPolynomial (Fin 0) R)) := by
    simpa only [Nat.zero_add] using (inferInstance :
      SmoothOfRelativeDimension (0 + 1) (P1.ιU (MvPolynomial (Fin 0) R) ≫ P1.π (MvPolynomial (Fin 0) R)))
  have he (s : Spec (.of (MvPolynomial (Fin 0) R))) : topologicalKrullDim
      ↥((P1.ιU (MvPolynomial (Fin 0) R) ≫ P1.π (MvPolynomial (Fin 0) R)).base ⁻¹' {s}) ≤ ((1 : ℕ) : WithBot ℕ∞) :=
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le _ 1 s
  have hEu : IsUnit (ℓ : Γ(Spec (.of (MvPolynomial (Fin 0) R)), ⊤)) :=
    isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 0) R)))) ℓ hℓ
  haveI : LocallyOfFiniteType (cx.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 0) R)))) :=
    inferInstance
  haveI : LocallyOfFiniteType (P1.π (MvPolynomial (Fin 0) R) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 0) R)))) := inferInstance
  have h₄ : cx.j ≫ cx.p = ((a.j ≫ (a.p ≫ (relativePolynomialSuccIso R 0).inv)) ≫ P1.ιU (MvPolynomial (Fin 0) R)) ≫
      P1.π (MvPolynomial (Fin 0) R) := by
    rw [cx.fac, ← hx₀, ← Category.assoc a.j, a.fac]
    simp only [Category.assoc]
  haveI : ∀ ν, ((lerayShriekAb cx.j cx.p).obj ((CurveTr.Dsh ℓ X ⋙ Sp _ 0).obj ν)).IsLE ((2 * 1 : ℕ) : ℤ) :=
    fun ν => finiteFirst_isLE_total ℓ (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 0) R))))
      a.j (a.p ≫ (relativePolynomialSuccIso R 0).inv) (P1.ιU (MvPolynomial (Fin 0) R)) (P1.π (MvPolynomial (Fin 0) R)) cx.j cx.p
      ha₁ hr₂ hcx h₄ 1 he hEu ν
  haveI : LocallyOfFiniteType (c.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K R))) := inferInstance
  haveI : LocallyOfFiniteType ((relativePolynomialModel K R 0).p ≫ Spec.map (CommRingCat.ofHom (algebraMap K R))) := inferInstance
  haveI : SmoothOfRelativeDimension 0 ((relativePolynomialModel K R 0).j ≫ (relativePolynomialModel K R 0).p) := (relativePolynomialModel K R 0).fac.symm ▸ relativePolynomial_smooth R 0
  have hdD (s : Spec (.of R)) : topologicalKrullDim ↥(((relativePolynomialModel K R 0).j ≫ (relativePolynomialModel K R 0).p).base ⁻¹' {s}) ≤ (0 : ℕ) :=
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le ((relativePolynomialModel K R 0).j ≫ (relativePolynomialModel K R 0).p) 0 s
  have hS : IsUnit (ℓ : Γ(Spec (.of R), ⊤)) := isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K R))) ℓ hℓ
  have hD0 : (relativePolynomialModel K R 0).j ≫ (relativePolynomialModel K R 0).p = e0.inv := by
    rw [(relativePolynomialModel K R 0).fac]; exact (Iso.hom_comp_eq_id e0).1 he0
  have h₃ : c.j ≫ c.p = ((cx.j ≫ cx.p) ≫ (relativePolynomialModel K R 0).j) ≫ (relativePolynomialModel K R 0).p := by
    change c.j ≫ c.p = ((c.j ≫ c.p ≫ e0.hom) ≫ (relativePolynomialModel K R 0).j) ≫ (relativePolynomialModel K R 0).p
    simp only [Category.assoc]; rw [hD0]; simp

  have hJa : IsPullback (𝟙 X) aw.j a₂.j (𝟙 aw.P) := IsPullback.id_horiz aw.j
  have hPa : IsPullback (𝟙 aw.P) aw.p a₂.p vY := IsPullback.of_horiz_isIso ⟨by simp [a₂]⟩
  have hJc : IsPullback (𝟙 X) c.j cx.j (𝟙 c.P) := IsPullback.id_horiz c.j
  have hPc : IsPullback (𝟙 c.P) c.p cx.p (Spec.map (CommRingCat.ofHom φ.toRingHom)) :=
    IsPullback.of_horiz_isIso ⟨by simp; rfl⟩
  have e9g := chartLineAt_baseChange ℓ hℓ φ (w ≫ vY) a₂ ha₂ hx₀' cx hcx w aw haw hx c hc hJa hPa hJ hP hJc hPc ν
  have hβ : IsIso ((higherShriekBaseChangeLevels ℓ cx.j cx.p c.j c.p hJc hPc (2 * 1)).app ν) := by
    haveI := isIso_higherShriekBaseChange_of_etale cx.j cx.p c.j c.p hJc hPc (2 * 1)
    simp only [higherShriekBaseChangeLevels, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.associator_inv_app, Functor.associator_hom_app, Category.id_comp]
    infer_instance

  let e0' : Spec (.of R) ≅ Spec (.of (MvPolynomial (Fin 0) R)) := asIso (Spec.map (CommRingCat.ofHom φ.toRingHom))
  have hD0' : (relativePolynomialModel K R 0).j ≫ (relativePolynomialModel K R 0).p = e0'.inv := by
    rw [hD0]
    exact (IsIso.inv_eq_of_hom_inv_id (f := Spec.map (CommRingCat.ofHom φ.toRingHom)) e0.hom_inv_id).symm
  obtain ⟨N₀⟩ := higherShriekZero_iso_pullback (relativePolynomialModel K R 0).j (relativePolynomialModel K R 0).p e0' hD0'
  have N : RfShriek.higher (relativePolynomialModel K R 0).j (relativePolynomialModel K R 0).p 0 ≅
      smallEtalePullback (Spec.map (CommRingCat.ofHom φ.toRingHom)) := N₀

  have h8a := relativeChartAt_succ_eq_line ℓ hℓ R 0 u a ha C hC hf c hc ha₁ hx₀ cx hcx h₃ hdD hS
  have h9 := chartLineAt_indep ℓ hℓ (MvPolynomial (Fin 0) R) (u ≫ (relativePolynomialSuccIso R 0).inv) (w ≫ vY) hx₀ hx₀' (⟨a.P, a.j, a.p ≫ (relativePolynomialSuccIso R 0).inv, by rw [← Category.assoc, a.fac]⟩ : Model (u ≫ (relativePolynomialSuccIso R 0).inv)) ha₁ a₂ ha₂ cx hcx
  have hT := (NatTrans.congr_app h8a ν).trans (q_read _ _ _ _ _ _ ν)
  have hm := congrArg (fun φ => (RfShriek.higher (relativePolynomialModel K R 0).j (relativePolynomialModel K R 0).p (2 * 0)).map (φ.app ν)) h9
  have hN := N.hom.naturality ((chartLineAt ℓ hℓ (MvPolynomial (Fin 0) R) (w ≫ vY) a₂ ha₂ hx₀' cx hcx).app ν)
  have hN' : @CategoryStruct.comp _ _
        ((RfShriek.higher (relativePolynomialModel K R 0).j (relativePolynomialModel K R 0).p (2 * 0)).obj
          ((CurveTr.Dsh ℓ X ⋙ higher cx (2 * 1)).obj ν))
        ((RfShriek.higher (relativePolynomialModel K R 0).j (relativePolynomialModel K R 0).p (2 * 0)).obj ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin 0) R)))).obj ν))
        ((smallEtalePullback (Spec.map (CommRingCat.ofHom φ.toRingHom))).obj
          (const (Spec (.of (MvPolynomial (Fin 0) R))) ((CurveTr.Lseq ℓ).obj ν)))
        ((RfShriek.higher (relativePolynomialModel K R 0).j (relativePolynomialModel K R 0).p (2 * 0)).map
          ((chartLineAt ℓ hℓ (MvPolynomial (Fin 0) R) (w ≫ vY) a₂ ha₂ hx₀' cx hcx).app ν))
        (N.app ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin 0) R)))).obj ν)).hom =
      @CategoryStruct.comp _ _
        ((RfShriek.higher (relativePolynomialModel K R 0).j (relativePolynomialModel K R 0).p (2 * 0)).obj
          ((CurveTr.Dsh ℓ X ⋙ higher cx (2 * 1)).obj ν))
        ((CurveTr.Dsh ℓ X ⋙ RfShriek.higher cx.j cx.p (2 * 1) ⋙ smallEtalePullback (Spec.map (CommRingCat.ofHom φ.toRingHom))).obj ν)
        ((smallEtalePullback (Spec.map (CommRingCat.ofHom φ.toRingHom))).obj
          (const (Spec (.of (MvPolynomial (Fin 0) R))) ((CurveTr.Lseq ℓ).obj ν)))
        (N.app ((CurveTr.Dsh ℓ X ⋙ higher cx (2 * 1)).obj ν)).hom
        ((smallEtalePullback (Spec.map (CommRingCat.ofHom φ.toRingHom))).map
          ((chartLineAt ℓ hℓ (MvPolynomial (Fin 0) R) (w ≫ vY) a₂ ha₂ hx₀' cx hcx).app ν)) := hN
  have s1 := q_s1n _ hT h9
  have s2 := q_s2 s1 hN'
  have s3 := q_s3n _ s2 e9g rfl
  exact ⟨_, _, q_iso inferInstance inferInstance hβ, q_iso inferInstance inferInstance inferInstance, s3⟩

end WeilConjectures.Etale
end

end
