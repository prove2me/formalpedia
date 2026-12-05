-- Prove2me | Definitions.hex_c0.hex_30.Def_WeilConjectures_P1Proper_LimitDescentGlobalHeavy
-- name    : WeilConjectures_P1Proper_LimitDescentGlobalHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:37:21.625739+00:00
-- url     : https://prove2.me/theorems/c0304f05-c434-5d64-8e36-ac5b3861f158
-- title:
--   Descent of finite étale charts to a finitely generated subalgebra
-- statement:
--   Let $R_0$ be noetherian, $g:Y\to Z$ quasi-compact and quasi-separated over $\operatorname{Spec}R_0$, and $B$ an $R_0$-algebra. Finite étale charts over $Z_B$ already come from a finitely generated $R_0$-subalgebra of $B$ (`exists_fg_chart`).
--
--   **Formalization Note.** Companion file of `WeilConjectures_P1Proper_LimitDescentGlobal`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   EGA IV₃, 8.10.5 (x) and EGA IV₄, 17.7.8 (ii); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_00.hex_53.Def_WeilConjectures_P1Proper_LimitDescentScheme
import Definitions.hex_80.hex_92.Def_WeilConjectures_P1Proper_TensorBaseChangeLimit
import Theorems.hex_99.hex_9c.Thm_WeilConjectures_P1Proper_LimitDescent_exists_fg_allBC_of_affine

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Descent of finite étale charts to a finitely generated subalgebra -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace WeilConjectures.P1Proper.LimitDescent

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]

theorem exists_fg_chart [IsNoetherianRing R₀] {Y Z Z_B : Scheme.{u}} (g : Y ⟶ Z)
    (fZ : Z ⟶ Spec (CommRingCat.of R₀)) [QuasiCompact g] [QuasiSeparated g]
    [LocallyOfFiniteType g] {iB : Z_B ⟶ Z} {sB : Z_B ⟶ Spec (CommRingCat.of B)}
    (hsqB : IsPullback iB sB fZ (Spec.map (CommRingCat.ofHom (algebraMap R₀ B))))
    (hB : AllBC FinEt g iB) (Rk : CommRingCat.{u}) (j : Spec Rk ⟶ Z)
    [LocallyOfFiniteType (j ≫ fZ)] :
    ∃ T : Subalgebra R₀ B, T.FG ∧ ∀ T' : Subalgebra R₀ B, T ≤ T' →
      ∀ {V : Scheme.{u}} (w : V ⟶ Spec Rk) (t : V ⟶ Spec (CommRingCat.of T')),
        w ≫ j ≫ fZ = t ≫ Spec.map (CommRingCat.ofHom (algebraMap R₀ T')) →
          AllBC FinEt g (w ≫ j) := by
  let ψ : CommRingCat.of R₀ ⟶ Rk := Spec.preimage (j ≫ fZ)
  have hψ : Spec.map ψ = j ≫ fZ := Spec.map_preimage _
  let _ : Algebra R₀ Rk := ψ.hom.toAlgebra
  have hψa : CommRingCat.ofHom (algebraMap R₀ Rk) = ψ := rfl
  have : Algebra.FiniteType R₀ Rk := by
    have : LocallyOfFiniteType (Spec.map ψ) := by rw [hψ]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp this
  obtain ⟨T, hT, H⟩ := exists_fg_allBC_of_affine (R₀ := R₀) (B := B) Rk (pullback.snd g j) (by
    refine allBC_of_isPullback_comp (IsPullback.of_hasPullback g j) ?_
    have hcond : (Spec.map (CommRingCat.ofHom (algebraMap Rk (Rk ⊗[R₀] B))) ≫ j) ≫ fZ =
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R₀) (A := Rk)
          (B := B)).toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap R₀ B)) := by
      rw [Category.assoc, ← hψ, ← hψa, specMap_comp_specMap, specMap_comp_specMap]
      congr 2
      rw [← IsScalarTower.algebraMap_eq]
      exact (Algebra.TensorProduct.includeRight (R := R₀) (A := Rk) (B := B)).comp_algebraMap.symm
    rw [← hsqB.lift_fst _ _ hcond]
    exact allBC_comp hB _)
  refine ⟨T, hT, fun T' hT' V w t hwt ↦ ?_⟩
  have hcond : w ≫ Spec.map (CommRingCat.ofHom (algebraMap R₀ Rk)) =
      t ≫ Spec.map (CommRingCat.ofHom (algebraMap R₀ T')) := by
    rw [hψa, hψ, hwt]
  have hw := (isPullback_spec_tensor R₀ Rk T').lift_fst w t hcond
  refine allBC_comp_of_isPullback (IsPullback.of_hasPullback g j) ?_
  rw [← hw]
  exact allBC_comp (H T' hT') _

end WeilConjectures.P1Proper.LimitDescent


