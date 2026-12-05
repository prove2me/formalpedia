-- Prove2me | Definitions.hex_45.hex_f6.Def_WeilConjectures_TraceFormula_ProjLinForm
-- name    : WeilConjectures_TraceFormula_ProjLinForm
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:28:13.150134+00:00
-- url     : https://prove2.me/theorems/45f61a69-7610-518d-a3e3-3ef56d7e723d
-- title:
--   Linear forms and their non-vanishing loci in projective space
-- statement:
--   `linForm w` $=\sum_j w_jX_j$ is homogeneous of degree 1; its non-vanishing locus `DL w` in $\mathbb P^M_R$ is affine, and the preimage of `DL w` under a morphism described by coordinates $c$ is the locus where $\sum_j w_jc_j$ is invertible.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5c.hex_70.Def_WeilConjectures_TraceFormula_ProjMu

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Linear forms and their non-vanishing loci in projective space -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization Opposite MvPolynomial

namespace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] {M : ℕ}

/-- The linear form `∑ j, w j • X j`. -/
def linForm (w : Fin (M + 1) → R) : MvPolynomial (Fin (M + 1)) R := ∑ j, C (w j) * X j

lemma linForm_mem (w : Fin (M + 1) → R) :
    linForm w ∈ MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R 1 := by
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [mem_homogeneousSubmodule]
  simpa using (isHomogeneous_C_mul_X (w j) j)

/-- The open of projective space where the linear form `linForm w` does not vanish. -/
abbrev DL (w : Fin (M + 1) → R) : (PS R M).Opens :=
  Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R) (linForm w)

lemma isAffineOpen_DL (w : Fin (M + 1) → R) : IsAffineOpen (DL w) :=
  Proj.isAffineOpen_basicOpen _ _ (linForm_mem w) one_pos

lemma isLocalizationElem_linForm (w : Fin (M + 1) → R) (k : Fin (M + 1)) :
    Away.isLocalizationElem (ProjSpace.X_mem_one R M k) (linForm_mem w) =
      ∑ j, algebraMap R _ (w j) * ProjSpace.ratio R M k j := by
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk, show ∀ y : Away (homogeneousSubmodule (Fin (M + 1)) R) (X k), y.val =
    algebraMap _ (Localization.Away (X k : MvPolynomial (Fin (M + 1)) R)) y from fun _ ↦ rfl,
    map_sum, pow_one, linForm, Localization.mk_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.val_mul,
    ProjSpace.val_algebraMap, ProjSpace.ratio, Away.val_mk,
    ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]
  congr 1
  ext
  simp

lemma DX_inf_DL (w : Fin (M + 1) → R) (k : Fin (M + 1)) :
    DX R M k ⊓ DL w = (PS R M).basicOpen (Proj.awayToSection _ (X k)
      (∑ j, algebraMap R _ (w j) * ProjSpace.ratio R M k j)) := by
  rw [← isLocalizationElem_linForm]
  exact basicOpen_inf_eq _ (ProjSpace.X_mem_one R M k) one_pos (linForm_mem w) one_pos

/-- The image in `Γ(T, V)` of an element of `R`, along a morphism `T ⟶ Spec R`. -/
abbrev pullR {T : Scheme.{0}} (F : T ⟶ Spec (.of R)) (V : T.Opens) (r : R) : Γ(T, V) :=
  F.appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of R)).inv r)

variable {T : Scheme.{0}}

lemma resT_pullR (F : T ⟶ Spec (.of R)) {U V : T.Opens} (h : U ≤ V) (r : R) :
    resT h (pullR F V r) = pullR F U r := appLE_resT _ _ _ _

theorem Describes.preimage_DL {a : T ⟶ PS R M} {V : T.Opens} {c : Fin (M + 1) → Γ(T, V)}
    (hd : Describes a V c) (w : Fin (M + 1) → R) :
    a ⁻¹ᵁ DL w ⊓ V = T.basicOpen (∑ j, pullR (a ≫ ProjSpace.π R M) V (w j) * c j) := by
  let F := a ≫ ProjSpace.π R M
  let σ := ∑ j, pullR F V (w j) * c j
  have key : ∀ k, a ⁻¹ᵁ DL w ⊓ T.basicOpen (c k) = T.basicOpen σ ⊓ T.basicOpen (c k) := by
    intro k
    let B := T.basicOpen (c k)
    have hB : B ≤ a ⁻¹ᵁ DX R M k := hd.le k
    let s := Proj.awayToSection _ (X k) (∑ j, algebraMap R _ (w j) * ProjSpace.ratio R M k j)
    have h1 : a ⁻¹ᵁ DL w ⊓ B = T.basicOpen (a.appLE (DX R M k) B hB s) := by
      rw [Scheme.basicOpen_appLE, ← DX_inf_DL, Scheme.Hom.preimage_inf, inf_comm,
        ← inf_assoc, inf_eq_left.2 hB]
    have hu := isUnit_resT_basicOpen (c k) (le_refl B)
    have h2 : a.appLE (DX R M k) B hB s * resT (T.basicOpen_le (c k)) (c k) =
        resT (T.basicOpen_le (c k)) σ := by
      simp only [s, σ, map_sum, map_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [awayToSection_algebraMap, appLE_appLE, mul_assoc, hd.ratio k j hB, resT_pullR]
    rw [h1]
    calc T.basicOpen (a.appLE (DX R M k) B hB s)
        = T.basicOpen (a.appLE (DX R M k) B hB s) ⊓
            T.basicOpen (resT (T.basicOpen_le (c k)) (c k)) := by
          rw [Scheme.basicOpen_of_isUnit _ hu]; exact (inf_eq_left.2 (T.basicOpen_le _)).symm
      _ = T.basicOpen σ ⊓ B := by rw [← Scheme.basicOpen_mul, h2, basicOpen_resT, inf_comm]
  have hV := hd.iSup_eq
  calc a ⁻¹ᵁ DL w ⊓ V = a ⁻¹ᵁ DL w ⊓ ⨆ k, T.basicOpen (c k) := by rw [hV]
    _ = ⨆ k, a ⁻¹ᵁ DL w ⊓ T.basicOpen (c k) := inf_iSup_eq _ _
    _ = ⨆ k, T.basicOpen σ ⊓ T.basicOpen (c k) := by simp_rw [key]
    _ = T.basicOpen σ ⊓ V := by rw [← inf_iSup_eq, hV]
    _ = T.basicOpen σ := inf_eq_left.2 (T.basicOpen_le _)

end WeilConjectures.TraceFormula.Proj


