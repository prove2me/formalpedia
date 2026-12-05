-- Prove2me | Definitions.hex_de.hex_d5.Def_WeilConjectures_TraceFormula_FinitenessCoverRelHeavy
-- name    : WeilConjectures_TraceFormula_FinitenessCoverRelHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:29:21.330416+00:00
-- url     : https://prove2.me/theorems/ded51bcd-a42e-5713-9c1d-63e1f5e5b54f
-- title:
--   Restriction of a locally framed sheaf
-- statement:
--   If $L$ is locally framed over $U$, its restriction to $U$ is locally framed (`locFramed_restr`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101 (a sheaf is finite locally constant if and only if it is represented by a finite étale scheme). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_d4.hex_65.Thm_WeilConjectures_TraceFormula_Finiteness_isFrame_restr_iff
import Definitions.hex_af.hex_43.Def_WeilConjectures_TraceFormula_FinitenessCoverRel

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction of a locally framed sheaf -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.Torsor

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}}

variable (L : SmallEtaleAbelianSheaf X) {M₀ : Type u} [AddCommGroup M₀] [Finite M₀]

lemma locFramed_restr {U : X.Etale} (hL : LocFramedOver L M₀ U) :
    LocFramed (Lr U.hom L) M₀ := by
  intro u
  obtain ⟨W, w, f, hf, y, hy⟩ := hL u
  let a := toTopU w
  refine ⟨liftObj U.hom a, frRes f (liftIso U.hom a).hom, ?_, y, ?_⟩
  · exact (isFrame_restr_iff U.hom L _).2 (hf.restrict _)
  · change (w.left ≫ 𝟙 _) y = u
    rw [Category.comp_id]
    exact hy

end WeilConjectures.TraceFormula.Finiteness


