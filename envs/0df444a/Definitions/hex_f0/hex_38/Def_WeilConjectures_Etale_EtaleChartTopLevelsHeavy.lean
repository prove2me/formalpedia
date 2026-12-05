-- Prove2me | Definitions.hex_f0.hex_38.Def_WeilConjectures_Etale_EtaleChartTopLevelsHeavy
-- name    : WeilConjectures_Etale_EtaleChartTopLevelsHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-04T00:35:50.585881+00:00
-- url     : https://prove2.me/theorems/f038078f-461b-56d6-95f0-a5d77f6b2734
-- title:
--   The trace of $\mathbb A^e_{A'}$ over $A$ through a quasi-finite flat $\operatorname{Spec}A'\to\operatorname{Spec}A$
-- statement:
--   For $u:\operatorname{Spec}A'\to\operatorname{Spec}A$ flat, of finite presentation and quasi-finite with a finite locally projective model $m$, a model $C'$ of $\mathbb A^e_{A'}\to\operatorname{Spec}A'$ and a model $c$ of $\mathbb A^e_{A'}\to\operatorname{Spec}A$, `etaleChartTopLevels` is the trace $R^{2e}(c)_!\Lambda_\nu\to\Lambda_\nu$: the native Leray corner $R^{2e}(c)_!\cong R^0(m)_!\circ R^{2e}(C')_!$, then $R^0(m)_!$ of the top trace of $\mathbb A^e_{A'}$, then the degree-zero trace of $m$.\n\n**Formalization Note.** This bundle holds only this trace; its body is expensive to elaborate, so it is kept apart and the statements that use it import it from here.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 b), p. 359; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.3, pp. 263–264; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.8, pp. 216–217. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_d7.hex_22.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_topologicalKrullDim_preimage_singleton_le
import Definitions.hex_99.hex_b2.Def_WeilConjectures_PoincareDuality_TraceFKChartTopLevelsHeavy1
import Definitions.hex_fe.hex_74.Def_WeilConjectures_PoincareDuality_TraceFKRelativeAffineSpaceTopHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The trace of $\mathbb A^e_{A'}$ over $A$ through a quasi-finite flat $\operatorname{Spec}A'\to\operatorname{Spec}A$ -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- The trace `R^{2e}(c)_! Λ_ν ⟶ Λ_ν` of `𝔸^e_{A'}` over `Spec A`, through the Leray corner, the top trace of `𝔸^e_{A'}` and the degree-zero trace of the finite model of `u`. -/
def etaleChartTopLevels (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0)
    (A A' : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A'] (e : ℕ)
    (u : Spec (.of A') ⟶ Spec (.of A)) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (m : Model u) [IsFinite m.p] (hm : LocallyProjective K m.p)
    (C' : Model (Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A')))))
    (hC' : LocallyProjective K C'.p)
    (c : Model (Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A'))) ≫ u))
    (hc : LocallyProjective K c.p) :
    CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) A'))) ⋙ higher c (2 * (0 + e)) ⟶
      CurveTr.Dsh ℓ (Spec (.of A)) := by
  let Y : Scheme.{0} := Spec (.of A')
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  letI : IsNoetherianRing A' := Algebra.FiniteType.isNoetherianRing K A'
  letI : IsLocallyNoetherian Y := inferInstanceAs (IsLocallyNoetherian (Spec (.of A')))
  have : IsNoetherianRing (MvPolynomial (Fin e) A') := inferInstance
  let w := Spec.map (CommRingCat.ofHom (algebraMap K A))
  letI : LocallyOfFiniteType w := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A)))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hq : SmoothOfRelativeDimension e (C'.j ≫ C'.p) :=
    C'.fac.symm ▸ relativePolynomial_smooth A' e
  have hfin : LocallyQuasiFinite (m.j ≫ m.p) := m.fac.symm ▸ inferInstanceAs (LocallyQuasiFinite u)
  have hdim₀ (s : Spec (.of A)) : topologicalKrullDim ↥((m.j ≫ m.p).base ⁻¹' {s}) ≤ 0 := by
    have hdis := (m.j ≫ m.p).isDiscrete_preimage_singleton s
    have : DiscreteTopology ↥((m.j ≫ m.p).base ⁻¹' {s}) := isDiscrete_iff_discreteTopology.mp hdis
    exact topologicalKrullDim_zero_of_discreteTopology _
  have hdim (y : Y) : topologicalKrullDim ↥((C'.j ≫ C'.p).base ⁻¹' {y}) ≤ e :=
    AlgebraicGeometry.SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le (C'.j ≫ C'.p) e y
  have hfac : c.j ≫ c.p = ((C'.j ≫ C'.p) ≫ m.j) ≫ m.p := by
    rw [c.fac, C'.fac, Category.assoc, m.fac]
  have hY : IsUnit (ℓ : Γ(Y, ⊤)) := isUnit_natCast (u ≫ w) ℓ hℓ
  have hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤)) := isUnit_natCast w ℓ hℓ
  let E := lerayNativeLevelsNatIso w c.j c.p m.j m.p C'.j C'.p
    hc hm hC' hfac 0 e ℓ hdim₀ hdim hY hS
  let σ := Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst m)
  exact (E : CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) A'))) ⋙ higher c (2 * (0 + e)) ≅
      CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) A'))) ⋙ higher C' (2 * e) ⋙ higher m (2 * 0)).hom ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (relativeAffineSpaceTop ℓ hℓ A' e C' hC').hom (higher m (2 * 0)) ≫
      (Functor.associator _ _ _).hom ≫ σ

end WeilConjectures.Etale


