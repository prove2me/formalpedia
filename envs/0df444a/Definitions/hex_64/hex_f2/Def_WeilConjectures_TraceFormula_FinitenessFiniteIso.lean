-- Prove2me | Definitions.hex_64.hex_f2.Def_WeilConjectures_TraceFormula_FinitenessFiniteIso
-- name    : WeilConjectures_TraceFormula_FinitenessFiniteIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T08:59:41.348077+00:00
-- url     : https://prove2.me/theorems/64f20c71-3219-57ea-b8c4-8e2e7c21f5e8
-- title:
--   Finite morphisms to an affine scheme and empty schemes
-- statement:
--   Every sheaf on an empty scheme is zero; $\operatorname{Spec}$ of a tensor product is a pullback (`isPullback_SpecTensor`); a finite $\pi:Y\to\operatorname{Spec}R$ is $\operatorname{Spec}$ of a finite ring map up to isomorphism (`exists_eq_comp_SpecMap`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_15.hex_44.Def_FiniteFields_Etale_StratificationComplement
import Definitions.hex_6f.hex_9c.Def_WeilConjectures_Etale_EtaleGenericFinitenessSchemes
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
import Definitions.hex_be.hex_6d.Def_WeilConjectures_Etale_FiniteEtaleAlgebraSplitting
import Definitions.hex_1f.hex_16.Def_WeilConjectures_Etale_FiniteEtaleSplitting
import Definitions.hex_23.hex_1b.Def_WeilConjectures_Etale_FiniteStrataStratification
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Definitions.hex_1f.hex_2b.Def_WeilConjectures_TraceFormula_FinitenessFiniteClosed
import Definitions.hex_7f.hex_15.Def_WeilConjectures_TraceFormula_FinitenessFiniteNoeth

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite morphisms to an affine scheme and empty schemes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
open scoped TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

lemma isZero_of_isEmpty {T : Scheme.{u}} [IsEmpty T] (F : SmallEtaleAbelianSheaf T) : IsZero F :=
  isZero_of_isZero_obj F fun W ↦
    have : IsEmpty W.left := ⟨fun w ↦ IsEmpty.false (α := T) (W.hom w)⟩
    isZero_obj_of_isEmpty F W

section Tensor

variable (R S B : Type u) [CommRing R] [CommRing S] [CommRing B] [Algebra R S] [Algebra R B]

lemma isPullback_SpecTensor :
    IsPullback (Spec.map (CommRingCat.ofHom (S := S ⊗[R] B)
        (Algebra.TensorProduct.includeRight.toRingHom)))
      (Spec.map (CommRingCat.ofHom (S := S ⊗[R] B) Algebra.TensorProduct.includeLeftRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap R B)))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R S B)).flip

end Tensor

theorem exists_eq_comp_SpecMap {R : CommRingCat.{u}} {Y : Scheme.{u}} (π : Y ⟶ Spec R)
    [IsFinite π] :
    ∃ (B : CommRingCat.{u}) (e : Y ≅ Spec B) (φ : R ⟶ B), φ.hom.Finite ∧ π = e.hom ≫ Spec.map φ := by
  have : IsAffine Y := isAffine_of_isAffineHom π
  refine ⟨Γ(Y, ⊤), Y.isoSpec, (Scheme.ΓSpecIso R).inv ≫ π.appTop, ?_, ?_⟩
  · have e : Spec.map ((Scheme.ΓSpecIso R).inv ≫ π.appTop) = Y.isoSpec.inv ≫ π := by
      rw [Spec.map_comp, ← Scheme.isoSpec_inv_naturality, Scheme.isoSpec_Spec_inv]
    have : IsFinite (Spec.map ((Scheme.ΓSpecIso R).inv ≫ π.appTop)) := by rw [e]; infer_instance
    exact (IsFinite.SpecMap_iff _).mp this
  · rw [Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality, Category.assoc,
      Scheme.isoSpec_Spec_hom, ← Spec.map_comp]
    simp

end WeilConjectures.TraceFormula.Finiteness


