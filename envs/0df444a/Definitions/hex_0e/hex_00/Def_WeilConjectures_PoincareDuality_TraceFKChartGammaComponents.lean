-- Prove2me | Definitions.hex_0e.hex_00.Def_WeilConjectures_PoincareDuality_TraceFKChartGammaComponents
-- name    : WeilConjectures_PoincareDuality_TraceFKChartGammaComponents
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:41.900294+00:00
-- url     : https://prove2.me/theorems/0e004018-5ad4-57a8-9eee-694fde1f6606
-- title:
--   Global sections of a coproduct of schemes are the product of the global sections
-- statement:
--   If a scheme $X$ is the coproduct of schemes $C_i$ with injections $j_i$, then `chartGammaComponents` is the ring isomorphism $\Gamma(X,\mathcal O_X)\cong\prod_i\Gamma(C_i,\mathcal O_{C_i})$, whose $i$-th component is restriction along $j_i$.
-- source:
--   Auxiliary material of this formalization (algebraic geometry), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global sections of a coproduct of schemes are the product of the global sections -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace WeilConjectures.PoincareDuality.TraceFK

variable {ι : Type} {X : Scheme.{0}} (C : ι → Scheme.{0})
  (j : ∀ i, C i ⟶ X) (h : IsColimit (Cofan.mk X j))

private def chartGammaComponentsLimit :
    IsLimit (Fan.mk Γ(X, ⊤) (fun i ↦ (j i).appTop)) :=
  isLimitFanMkObjOfIsLimit Scheme.Γ (fun i ↦ op (C i)) (fun i ↦ (j i).op)
    (Cofan.IsColimit.op h)

/-- `Γ(X, ⊤) ≃+* ∏ i, Γ(C i, ⊤)` for a coproduct `X` of the schemes `C i`. -/
def chartGammaComponents : Γ(X, ⊤) ≃+* (∀ i, Γ(C i, ⊤)) :=
  ((chartGammaComponentsLimit C j h).conePointUniqueUpToIso
    (CommRingCat.piFanIsLimit (fun i ↦ Γ(C i, ⊤)))).commRingCatIsoToRingEquiv

theorem chartGammaComponents_apply (x : Γ(X, ⊤)) (i : ι) :
    chartGammaComponents C j h x i = (j i).appTop x :=
  ConcreteCategory.congr_hom
    (IsLimit.conePointUniqueUpToIso_hom_comp (chartGammaComponentsLimit C j h)
      (CommRingCat.piFanIsLimit (fun i ↦ Γ(C i, ⊤))) ⟨i⟩) x

end WeilConjectures.PoincareDuality.TraceFK


