-- Prove2me | Definitions.hex_f8.hex_39.Def_WeilConjectures_TraceFormula_ProjMuFiniteHeavy2
-- name    : WeilConjectures_TraceFormula_ProjMuFiniteHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:41:22.051032+00:00
-- url     : https://prove2.me/theorems/f839adca-4760-54fd-94a2-fb1614dc8853
-- title:
--   The multiplication map of projective spaces is finite
-- statement:
--   If $R$ has $N+3$ elements with invertible pairwise differences, the multiplication map $\mu:\mathbb P^N_R\times\mathbb P^1_R\to\mathbb P^{N+1}_R$ is affine and finite (`isAffineHom_μ`, `isFinite_μ`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_d8.hex_c8.Thm_WeilConjectures_TraceFormula_Proj_preimage_DL_mu
import Definitions.hex_e2.hex_22.Def_WeilConjectures_TraceFormula_ProjMuFiniteHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The multiplication map of projective spaces is finite -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial

namespace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R]

variable {N : ℕ}

theorem isAffineHom_μ (lam : Fin (N + 3) → R) (hlam : ∀ s t, s ≠ t → IsUnit (lam s - lam t)) :
    IsAffineHom (μ R N) := by
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro z
  have hz : z ∈ ⨆ t, DL (evW (N + 1) (lam t)) := by rw [iSup_DL lam hlam]; trivial
  obtain ⟨t, ht⟩ := TopologicalSpace.Opens.mem_iSup.1 hz
  refine ⟨_, ht, isAffineOpen_DL _, ?_⟩
  rw [WeilConjectures.TraceFormula.Proj.preimage_DL_mu]
  exact isAffineOpen_fst_inf_snd _ _ (isAffineOpen_DL _) (isAffineOpen_DL _)

theorem isFinite_μ (lam : Fin (N + 3) → R) (hlam : ∀ s t, s ≠ t → IsUnit (lam s - lam t)) :
    IsFinite (μ R N) := by
  have : IsAffineHom (μ R N) := isAffineHom_μ lam hlam
  have : IsProper (μ R N ≫ ProjSpace.π R (N + 1)) := by
    rw [μ_π]
    infer_instance
  have : IsProper (μ R N) := IsProper.of_comp _ (ProjSpace.π R (N + 1))
  exact IsFinite.iff_isProper_and_isAffineHom.2 ⟨inferInstance, inferInstance⟩

end WeilConjectures.TraceFormula.Proj


