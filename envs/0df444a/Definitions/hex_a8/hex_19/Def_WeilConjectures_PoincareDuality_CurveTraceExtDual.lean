-- Prove2me | Definitions.hex_a8.hex_19.Def_WeilConjectures_PoincareDuality_CurveTraceExtDual
-- name    : WeilConjectures_PoincareDuality_CurveTraceExtDual
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:07:03.49663+00:00
-- url     : https://prove2.me/theorems/a819a967-eea9-5e3c-8282-7180467265c4
-- title:
--   Ext from finite constant sheaves into divisible coefficients
-- statement:
--   `pullbackExt`: pullback of Ext groups between constant sheaves; `extQEquiv ν s`: $\mathrm{Ext}^s_X(\Lambda_\nu,\mathbb Q_\ell/\mathbb Z_\ell)\cong H^s(X,\Lambda_\nu)$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_68.hex_11.Def_WeilConjectures_PoincareDuality_CurveTraceExtDualAux

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Ext from finite constant sheaves into divisible coefficients -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Assembly (iotaLam)

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Pullback

variable {X Y : Scheme.{0}} (g : Y ⟶ X)

/-- Pullback of Ext groups between constant sheaves. -/
def pullbackExt (A B : Ab.{1}) (s : ℕ) : Ext (const X A) (const X B) s →+ Ext (const Y A) (const Y B) s
    where
  toFun e := (Ext.mk₀ (constIso g A).inv).comp
    ((Ext.mapExactFunctor (smallEtalePullback g) e).comp (Ext.mk₀ (constIso g B).hom) (add_zero s))
    (zero_add s)
  map_zero' := by simp [Ext.mapExactFunctor_zero]
  map_add' a b := by simp [Ext.mapExactFunctor_add, Ext.add_comp, Ext.comp_add]

end Pullback

section ExtQEquiv

open WeilConjectures.Etale.ExtTors WeilConjectures.PoincareDuality.ExtQ

variable (X : Scheme.{0})

lemma postcomp_iso_bijective {A Y Z : SmallEtaleAbelianSheaf X} (j : Y ≅ Z) (s : ℕ) :
    Function.Bijective ((Ext.mk₀ j.hom).postcomp A (add_zero s)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨(Ext.mk₀ j.inv).postcomp A (add_zero s), ?_, ?_⟩
  · intro x
    simp only [postcomp_apply']
    rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.comp_mk₀_id]
  · intro x
    simp only [postcomp_apply']
    rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.comp_mk₀_id]

/-- `Ext^s(Λ_ν, ℚ_ℓ/ℤ_ℓ) ≅ H^s(X, Λ_ν)`. -/
def extQEquiv (ν s : ℕ) : Ext (const X (Lam.{0} ℓ ν)) (qSh ℓ X) s ≃+ Hfin ℓ X ν s :=
  (AddEquiv.ofBijective ((stg ℓ X ν s).e (qSh ℓ X) (epi_q ℓ X ν))
      ((stg ℓ X ν s).bij (qSh ℓ X) (epi_q ℓ X ν))).trans
    (AddEquiv.ofBijective ((Ext.mk₀ (jIso ℓ X ν).symm.hom).postcomp _ (add_zero s))
      (postcomp_iso_bijective X (jIso ℓ X ν).symm s))

end ExtQEquiv

end WeilConjectures.PoincareDuality


