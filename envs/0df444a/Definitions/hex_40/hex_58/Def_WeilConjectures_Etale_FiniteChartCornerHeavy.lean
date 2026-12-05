-- Prove2me | Definitions.hex_40.hex_58.Def_WeilConjectures_Etale_FiniteChartCornerHeavy
-- name    : WeilConjectures_Etale_FiniteChartCornerHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T23:26:07.566009+00:00
-- url     : https://prove2.me/theorems/4058bf13-b775-57e8-8b27-987e2e275ce5
-- title:
--   The Leray corner of degrees $(0,2d)$ for a finite model followed by a model
-- statement:
--   Let $K$ be algebraically closed, $A$ a finitely generated $K$-algebra, $b:X'\to X$ flat, of finite presentation and quasi-finite with a finite locally projective model $m$, $c$ a locally projective model of $f:X\to\operatorname{Spec}A$ whose fibres have dimension $\le d$, and $c'$ a model of $f'=fb$. `finiteChartCorner` is the isomorphism $R^{2d}(c')_!\Lambda_{X',\nu}\cong R^{2d}(c)_!R^0(m)_!\Lambda_{X',\nu}$, natural in $\nu$: the Leray corner of degrees $(0,2d)$ (the finite model contributes only in degree $0$).\n\n**Formalization Note.** This bundle holds only this isomorphism; its body is expensive to elaborate, so it is kept apart and the statements that use it import it from here.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.8, pp. 216–217; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.8.1, p. 217; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.7, p. 357. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ec.hex_8f.Def_WeilConjectures_PoincareDuality_TraceFKAffineTopTransport
import Definitions.hex_76.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKFiniteLerayTruncationZero
import Definitions.hex_26.hex_71.Def_WeilConjectures_PoincareDuality_TraceFKRelativeAffineStep
import Definitions.hex_c4.hex_dc.Def_WeilConjectures_PoincareDuality_TraceFKRelativePolynomialGeometry
import Theorems.hex_02.hex_c3.Thm_WeilConjectures_Etale_finiteFirst_isLE_first
import Theorems.hex_98.hex_53.Thm_WeilConjectures_PoincareDuality_TraceFK_constantLevelComplex_isLevel
import Theorems.hex_21.hex_1c.Thm_WeilConjectures_PoincareDuality_TraceFK_constantLevelShriek_isPrimary
import Definitions.hex_47.hex_a4.Def_WeilConjectures_Etale_LerayShriekLevelsHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Leray corner of degrees $(0,2d)$ for a finite model followed by a model -/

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

/-- The corner isomorphism `R^{2d}(c')_! Λ_ν ≅ R^{2d}(c)_! R⁰(m)_! Λ_ν`, natural in `ν`, for a finite model `m` of `b` and models `c`, `c'` of `f` and `b ≫ f`. -/
def finiteChartCorner (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (d : ℕ)
    {X X' : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace X']
    (b : X' ⟶ X) [Flat b] [LocallyOfFinitePresentation b] [LocallyQuasiFinite b]
    (m : Model b) [IsFinite m.p] (hm : LocallyProjective K m.p)
    {f : X ⟶ Spec (.of A)} (c : Model f) (hc : LocallyProjective K c.p)
    (hdf : ∀ s : Spec (.of A), topologicalKrullDim ↥(f.base ⁻¹' {s}) ≤ d)
    {f' : X' ⟶ Spec (.of A)} (hf' : b ≫ f = f') (c' : Model f') (hc' : LocallyProjective K c'.p) :
    CurveTr.Dsh ℓ X' ⋙ higher c' (2 * d) ≅
      CurveTr.Dsh ℓ X' ⋙ RfShriek.higher m.j m.p 0 ⋙ RfShriek.higher c.j c.p (2 * d) := by
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  haveI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤)) := isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K A))) ℓ hℓ
  have hdc : ∀ s : Spec (.of A), topologicalKrullDim ↥((c.j ≫ c.p).base ⁻¹' {s}) ≤ (d + 0 : ℕ) := by
    intro s; rw [c.fac]; exact hdf s
  have h₁ : c'.j ≫ c'.p = ((m.j ≫ m.p) ≫ c.j) ≫ c.p := by
    rw [c'.fac, m.fac, Category.assoc, c.fac, hf']
  haveI : ∀ x, ((lerayShriekAb m.j m.p).obj ((CurveTr.Dsh ℓ X' ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ) :=
    fun x => WeilConjectures.Etale.finiteFirst_isLE_first ℓ m.j m.p x
  exact lerayShriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K A))) c'.j c'.p c.j c.p m.j m.p hc' hc hm h₁
    (d + 0) 0 ℓ hdc hS (CurveTr.Dsh ℓ X') (WeilConjectures.PoincareDuality.TraceFK.constantLevelComplex_isLevel ℓ X')
    (fun x b => WeilConjectures.PoincareDuality.TraceFK.constantLevelShriek_isPrimary ℓ m.j m.p x b)

end WeilConjectures.Etale


