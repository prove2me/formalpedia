-- Prove2me | Definitions.hex_80.hex_f8.Def_WeilConjectures_Etale_ChartLineTopLevelsHeavy
-- name    : WeilConjectures_Etale_ChartLineTopLevelsHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T23:51:12.070487+00:00
-- url     : https://prove2.me/theorems/80f80186-4b23-5153-a9f0-9f223802f187
-- title:
--   The top-degree trace of a quasi-finite flat chart over the affine line
-- statement:
--   For $B$ finitely generated over an algebraically closed $K$, $u:X\to\mathbb A^1_B$ flat, of finite presentation and quasi-finite with a finite locally projective model $a$, and a model $c$ of $X\to\operatorname{Spec}B$, `chartLineTopLevels` is the trace $R^2(c)_!\Lambda_{X,\nu}\to\Lambda_{\operatorname{Spec}B,\nu}$: the native Leray corner $R^2(c)_!\cong R^2(\iota_U,\pi)_!\circ R^0(a)_!$ (with $\iota_U:\mathbb A^1_B\to\mathbb P^1_B$), then $R^2(\iota_U,\pi)_!$ of the degree-zero trace of $a$, then the top trace of the affine line (`affineLineTop`).\n\n**Formalization Note.** This bundle holds only this trace; its body is expensive to elaborate, so it is kept apart and the statements that use it import it from here.
-- source:
--   Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), II 1.6–1.9, pp. 139–140; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 b), p. 359. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_d7.hex_22.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_topologicalKrullDim_preimage_singleton_le
import Definitions.hex_4b.hex_87.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineTopLevelsHeavy2
import Definitions.hex_99.hex_b2.Def_WeilConjectures_PoincareDuality_TraceFKChartTopLevelsHeavy1
import Definitions.hex_79.hex_4a.Def_WeilConjectures_PoincareDuality_TraceFKLerayNativeLevelsHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The top-degree trace of a quasi-finite flat chart over the affine line -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- The trace `R²(c)_! Λ_ν ⟶ Λ_ν` of a quasi-finite flat chart `u : X ⟶ 𝔸¹_B`, through the native Leray corner, the degree-zero trace of the finite model and the top trace of the affine line. -/
def chartLineTopLevels (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0)
    (B : Type) [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {X : Scheme.{0}} (u : X ⟶ Spec (.of (Polynomial B)))
    [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [TopologicalSpace.NoetherianSpace X]
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (c : Model (u ≫ (P1.ιU B ≫ P1.π B))) (hc : LocallyProjective K c.p) :
    CurveTr.Dsh ℓ X ⋙ higher c (2 * 1) ⟶ CurveTr.Dsh ℓ (Spec (.of B)) := by
  let Y : Scheme.{0} := Spec (.of (Polynomial B))
  letI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  letI : IsLocallyNoetherian Y := inferInstanceAs (IsLocallyNoetherian (Spec (.of (Polynomial B))))
  let w := Spec.map (CommRingCat.ofHom (algebraMap K B))
  letI : LocallyOfFiniteType w := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K B)))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hr : LocallyProjective K (P1.π B) := by
    simpa only [Iso.refl_hom, Category.comp_id] using
      WeilConjectures.TraceFormula.Glue.locallyProjective_P1_π_comp K B (Iso.refl (Spec (.of B)))
  letI : SmoothOfRelativeDimension 1 (P1.ιU B ≫ P1.π B) := by
    simpa only [Nat.zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + 1) (P1.ιU B ≫ P1.π B))
  have hfin : LocallyQuasiFinite (a.j ≫ a.p) := a.fac.symm ▸ inferInstanceAs (LocallyQuasiFinite u)
  have hdim₀ (y : Y) : topologicalKrullDim ↥((a.j ≫ a.p).base ⁻¹' {y}) ≤ 0 := by
    have hdis := (a.j ≫ a.p).isDiscrete_preimage_singleton y
    have : DiscreteTopology ↥((a.j ≫ a.p).base ⁻¹' {y}) := isDiscrete_iff_discreteTopology.mp hdis
    exact topologicalKrullDim_zero_of_discreteTopology _
  have hdim (s : Spec (.of B)) : topologicalKrullDim ↥((P1.ιU B ≫ P1.π B).base ⁻¹' {s}) ≤ 1 :=
    AlgebraicGeometry.SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le (P1.ιU B ≫ P1.π B) 1 s
  have hfac : c.j ≫ c.p = ((a.j ≫ a.p) ≫ P1.ιU B) ≫ P1.π B := by
    rw [c.fac, a.fac, Category.assoc]
  have hY : IsUnit (ℓ : Γ(Y, ⊤)) :=
    isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap B (Polynomial B))) ≫ w) ℓ hℓ
  have hS : IsUnit (ℓ : Γ(Spec (.of B), ⊤)) := isUnit_natCast w ℓ hℓ
  let E : CurveTr.Dsh ℓ X ⋙ higher c (2 * 1) ≅
      CurveTr.Dsh ℓ X ⋙ higher a 0 ⋙ RfShriek.higher (P1.ιU B) (P1.π B) (2 * 1) :=
    lerayNativeLevelsNatIso w c.j c.p (P1.ιU B) (P1.π B) a.j a.p hc hr ha hfac 1 0 ℓ hdim hdim₀ hY hS
  let σ := Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst a)
  exact E.hom ≫ (Functor.associator _ _ _).inv ≫ Functor.whiskerRight
    ((Functor.associator _ _ _).hom ≫ σ) (RfShriek.higher (P1.ιU B) (P1.π B) (2 * 1)) ≫
      (affineLineTop ℓ hℓ B).hom

end WeilConjectures.Etale


