-- Prove2me | Definitions.hex_dd.hex_37.Def_WeilConjectures_Etale_TorsionKillingBasic
-- name    : WeilConjectures_Etale_TorsionKillingBasic
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:54:49.401961+00:00
-- url     : https://prove2.me/theorems/dd377928-c1c0-573d-b4a4-b6971360c90b
-- title:
--   Torsion annihilators and Ext along an exact left adjoint
-- statement:
--   - For an adjunction $L\dashv R$ between abelian categories with $L$ exact, if $c\in\operatorname{Ext}^n(A,N)$ maps to $0$ under $L$, then the adjoint of $c$ followed by any $N\to R(P)$ is zero (`extAdj_comp_mk₀_eq_zero`).
--   - Additive functors preserve $n\cdot\mathrm{id}=0$; a finite abelian group $M$, and the constant sheaf it defines, are killed by $\#M$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8d.hex_a6.Def_WeilConjectures_Etale_CohPullback
import Definitions.hex_cd.hex_8b.Def_WeilConjectures_Etale_FiniteCohomology
import Definitions.hex_1e.hex_84.Def_WeilConjectures_Etale_LambdaInjKill
import Definitions.hex_d1.hex_4d.Def_WeilConjectures_Etale_StalkwiseInjectivity
import Definitions.hex_dc.hex_4b.Def_WeilConjectures_Etale_TorsorCover

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Torsion annihilators and Ext along an exact left adjoint -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TorsionKilling

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

section Adj

variable {C : Type*} [Category* C] [Abelian C] {D : Type*} [Category* D] [Abelian D]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
  [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [HasExt.{u + 1} C] [HasExt.{u + 1} D]

lemma extAdj_comp_mk₀_eq_zero {A N : C} {P : D} {n : ℕ} (c : Ext.{u + 1} A N n)
    (hc : c.mapExactFunctor L = 0) (ψ : N ⟶ R.obj P) :
    extAdj adj A P n (c.comp (Ext.mk₀ ψ) (add_zero n)) = 0 := by
  rw [extAdj_apply, Ext.mapExactFunctor_comp, hc, Ext.zero_comp, Ext.zero_comp]

end Adj

section Tors

variable {X : Scheme.{u}}

lemma nsmul_id_map {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]
    (Φ : C ⥤ D) [Φ.Additive] {G : C} {n : ℕ} (h : n • 𝟙 G = 0) : n • 𝟙 (Φ.obj G) = 0 := by
  rw [← Φ.map_id, ← Functor.map_nsmul, h, Φ.map_zero]

lemma nsmul_id_ab (M : Ab.{u + 1}) [Finite (ToType M)] : Nat.card (ToType M) • 𝟙 M = 0 := by
  ext x
  change Nat.card (ToType M) • x = 0
  exact card_nsmul_eq_zero'

lemma nsmul_id_const (M : Ab.{u + 1}) [Finite (ToType M)] :
    Nat.card (ToType M) • 𝟙 (const X M) = 0 :=
  nsmul_id_map (constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}) (nsmul_id_ab M)

end Tors

end WeilConjectures.Etale.TorsionKilling


