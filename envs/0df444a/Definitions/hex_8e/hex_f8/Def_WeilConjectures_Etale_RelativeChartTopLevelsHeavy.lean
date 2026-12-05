-- Prove2me | Definitions.hex_8e.hex_f8.Def_WeilConjectures_Etale_RelativeChartTopLevelsHeavy
-- name    : WeilConjectures_Etale_RelativeChartTopLevelsHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-04T00:39:34.707822+00:00
-- url     : https://prove2.me/theorems/8ef876c4-8c89-5429-aeda-316e9607af67
-- title:
--   The top-degree trace of a quasi-finite flat chart over a base $A$
-- statement:
--   Let $K$ be algebraically closed, $\ell$ invertible, $A$ finitely generated over $K$ and $u:X\to\mathbb A^d_A$ flat, of finite presentation and quasi-finite with a finite locally projective model $a$; let $C$ be a model of $\mathbb A^d_A\to\operatorname{Spec}A$ and $c$ a model of $X\to\operatorname{Spec}A$. `relativeChartTopLevels` is the trace $R^{2d}(c)_!\Lambda_{X,\nu}\to\Lambda_{\operatorname{Spec}A,\nu}$, natural in $\nu$: the native Leray corner $R^{2d}(c)_!\cong R^{2d}(C)_!\circ R^0(a)_!$, then $R^{2d}(C)_!$ of the degree-zero (quasi-finite) trace of the finite model $a$, then the top trace of affine $d$-space over $A$ (`relativeAffineSpaceTop`).\n\n**Formalization Note.** This bundle holds only this trace; its body is expensive to elaborate, so it is kept apart and the statements that use it import it from here.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 b), p. 359; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.3, pp. 263–264; Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), II 1.6–1.11, pp. 139–143. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_d7.hex_22.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_topologicalKrullDim_preimage_singleton_le
import Definitions.hex_99.hex_b2.Def_WeilConjectures_PoincareDuality_TraceFKChartTopLevelsHeavy1
import Definitions.hex_fe.hex_74.Def_WeilConjectures_PoincareDuality_TraceFKRelativeAffineSpaceTopHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The top-degree trace of a quasi-finite flat chart over a base $A$ -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- The trace `R^{2d}(c)_! Λ_ν ⟶ Λ_ν` of a quasi-finite flat chart `u : X ⟶ 𝔸^d_A`: native Leray corner, degree-zero trace of the finite model of `u`, then the top trace of `𝔸^d_A`. -/
def relativeChartTopLevels (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0)
    (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (d : ℕ)
    {X : Scheme.{0}} (u : X ⟶ Spec (.of (MvPolynomial (Fin d) A)))
    [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [TopologicalSpace.NoetherianSpace X]
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
    (hC : LocallyProjective K C.p)
    (c : Model (u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
    (hc : LocallyProjective K c.p) :
    CurveTr.Dsh ℓ X ⋙ higher c (2 * d) ⟶ CurveTr.Dsh ℓ (Spec (.of A)) := by
  let Y : Scheme.{0} := Spec (.of (MvPolynomial (Fin d) A))
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have : IsNoetherianRing (MvPolynomial (Fin d) A) := inferInstance
  letI : IsLocallyNoetherian Y :=
    inferInstanceAs (IsLocallyNoetherian (Spec (.of (MvPolynomial (Fin d) A))))
  let w := Spec.map (CommRingCat.ofHom (algebraMap K A))
  letI : LocallyOfFiniteType w := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A)))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hq : SmoothOfRelativeDimension d (C.j ≫ C.p) :=
    C.fac.symm ▸ relativePolynomial_smooth A d
  have hfin : LocallyQuasiFinite (a.j ≫ a.p) := a.fac.symm ▸ inferInstanceAs (LocallyQuasiFinite u)
  have hdim₀ (y : Y) : topologicalKrullDim ↥((a.j ≫ a.p).base ⁻¹' {y}) ≤ 0 := by
    have hdis := (a.j ≫ a.p).isDiscrete_preimage_singleton y
    have : DiscreteTopology ↥((a.j ≫ a.p).base ⁻¹' {y}) := isDiscrete_iff_discreteTopology.mp hdis
    exact topologicalKrullDim_zero_of_discreteTopology _
  have hdim (s : Spec (.of A)) : topologicalKrullDim ↥((C.j ≫ C.p).base ⁻¹' {s}) ≤ d :=
    AlgebraicGeometry.SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le (C.j ≫ C.p) d s
  have hfac : c.j ≫ c.p = ((a.j ≫ a.p) ≫ C.j) ≫ C.p := by
    rw [c.fac, a.fac, Category.assoc, C.fac]
  have hY : IsUnit (ℓ : Γ(Y, ⊤)) :=
    isUnit_natCast
      (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) ≫ w) ℓ hℓ
  have hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤)) := isUnit_natCast w ℓ hℓ
  let E := lerayNativeLevelsNatIso w c.j c.p C.j C.p a.j a.p
    hc hC ha hfac d 0 ℓ hdim hdim₀ hY hS
  let σ := Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst a)
  have e : CurveTr.Dsh ℓ X ⋙ higher c (2 * d) ≅
      CurveTr.Dsh ℓ X ⋙ higher a 0 ⋙ higher C (2 * d) := by
    simpa only [Nat.add_zero, Nat.mul_zero] using E
  exact e.hom ≫ (Functor.associator _ _ _).inv ≫ Functor.whiskerRight
    ((Functor.associator _ _ _).hom ≫ σ) (higher C (2 * d)) ≫
      (relativeAffineSpaceTop ℓ hℓ A d C hC).hom

end WeilConjectures.Etale


