-- Prove2me | Definitions.hex_7f.hex_c6.Def_WeilConjectures_TraceFormula_FinitenessCdCurveSpread
-- name    : WeilConjectures_TraceFormula_FinitenessCdCurveSpread
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T10:04:33.891153+00:00
-- url     : https://prove2.me/theorems/7fc61cff-438f-5501-b530-fde456e1363d
-- title:
--   Étale objects of finite separable extensions and base change
-- statement:
--   - `etaleObjIso`: a $K$-isomorphism $L_1\cong L_2$ of finite separable extensions gives an isomorphism of the corresponding objects of the small étale site of $\operatorname{Spec}K$ (`etaleObjIso_inv_left`).
--   - `bc_map_left_fst`, `bc_map_left_snd`: the base change functor of small étale sites on morphisms, in terms of the two projections.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_52.hex_2d.Def_WeilConjectures_Etale_GenericLeray
import Definitions.hex_1a.hex_3d.Def_WeilConjectures_TraceFormula_FinitenessFiniteSep

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Étale objects of finite separable extensions and base change -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.GaloisCech

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

/-- The isomorphism of étale objects induced by a `K`-isomorphism of finite separable extensions. -/
def etaleObjIso (K : Type) [Field K] {L₁ L₂ : Type} [Field L₁] [Field L₂] [Algebra K L₁]
    [Algebra K L₂] [FiniteDimensional K L₁] [FiniteDimensional K L₂] [Algebra.IsSeparable K L₁]
    [Algebra.IsSeparable K L₂] (E : L₁ ≃ₐ[K] L₂) : etaleObj K L₁ ≅ etaleObj K L₂ :=
  MorphismProperty.Over.isoMk (Scheme.Spec.mapIso E.symm.toRingEquiv.toCommRingCatIso.op) (by
    change Spec.map (CommRingCat.ofHom E.symm.toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K L₂)) = Spec.map (CommRingCat.ofHom (algebraMap K L₁))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext x
    exact E.symm.commutes x)

lemma etaleObjIso_inv_left (K : Type) [Field K] {L₁ L₂ : Type} [Field L₁] [Field L₂]
    [Algebra K L₁] [Algebra K L₂] [FiniteDimensional K L₁] [FiniteDimensional K L₂]
    [Algebra.IsSeparable K L₁] [Algebra.IsSeparable K L₂] (E : L₁ ≃ₐ[K] L₂) :
    (etaleObjIso K E).inv.left = Spec.map (CommRingCat.ofHom E.toRingEquiv.toRingHom) :=
  rfl

lemma bc_map_left_fst {Y Z : Scheme.{0}} (g : Y ⟶ Z) {U V : Z.Etale} (h : V ⟶ U) :
    ((smallEtaleBaseChange g).map h).left ≫ pullback.fst U.hom g =
      pullback.fst V.hom g ≫ h.left := by
  unfold smallEtaleBaseChange
  exact pullback.lift_fst _ _ _

lemma bc_map_left_snd {Y Z : Scheme.{0}} (g : Y ⟶ Z) {U V : Z.Etale} (h : V ⟶ U) :
    ((smallEtaleBaseChange g).map h).left ≫ pullback.snd U.hom g = pullback.snd V.hom g := by
  unfold smallEtaleBaseChange
  exact pullback.lift_snd _ _ _

variable {k : Type} [Field k] {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
  [SmoothOfRelativeDimension 1 c]

attribute [local instance] Curve.rightAlg Curve.genericField

end WeilConjectures.TraceFormula.Finiteness


