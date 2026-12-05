-- Prove2me | Definitions.hex_e2.hex_22.Def_WeilConjectures_TraceFormula_ProjMuFiniteHeavy1
-- name    : WeilConjectures_TraceFormula_ProjMuFiniteHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:38:09.913156+00:00
-- url     : https://prove2.me/theorems/e222ded6-3723-5034-b984-e81a5f7873bf
-- title:
--   Projective space is covered by evaluation loci
-- statement:
--   For $M+2$ elements of $R$ with invertible pairwise differences, the opens `DL (evW M (lam t))` cover $\mathbb P^M_R$ (`iSup_DL`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_c8.hex_38.Thm_WeilConjectures_TraceFormula_Proj_iSup_basicOpen_eval
import Definitions.hex_cc.hex_57.Def_WeilConjectures_TraceFormula_ProjMuFinite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Projective space is covered by evaluation loci -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial

namespace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R]

theorem iSup_DL {M : ℕ} (lam : Fin (M + 2) → R) (hlam : ∀ s t, s ≠ t → IsUnit (lam s - lam t)) :
    ⨆ t, DL (evW M (lam t)) = ⊤ := by
  rw [eq_top_iff, ← iSup_DX (R := R) M]
  refine iSup_le fun k ↦ ?_
  have hd := Describes.of_le (V := DX R M k) (𝟙 (PS R M)) k le_rfl
  let F := 𝟙 (PS R M) ≫ ProjSpace.π R M
  rw [← WeilConjectures.TraceFormula.Proj.iSup_basicOpen_eval _ hd.iSup_eq (fun t ↦ pullR F (DX R M k) (lam t))
    (fun s t hst ↦ isUnit_pullR_sub F _ (hlam s t hst))]
  refine iSup_mono fun t ↦ ?_
  have e := hd.preimage_DL (evW M (lam t))
  rw [pullR_evW_sum, sum_pow_mul_eq_eval] at e
  rw [← e]
  exact inf_le_left

variable {N : ℕ}

end WeilConjectures.TraceFormula.Proj


