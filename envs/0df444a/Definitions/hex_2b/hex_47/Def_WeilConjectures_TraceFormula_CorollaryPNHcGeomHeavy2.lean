-- Prove2me | Definitions.hex_2b.hex_47.Def_WeilConjectures_TraceFormula_CorollaryPNHcGeomHeavy2
-- name    : WeilConjectures_TraceFormula_CorollaryPNHcGeomHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:33:28.888035+00:00
-- url     : https://prove2.me/theorems/2b476c84-bac0-58db-83bf-f35e5197c87c
-- title:
--   The projections of the graph correspondence are locally projective
-- statement:
--   `pG` and `qG` are locally projective over $\Omega$ (`locallyProjective_pG`, `locallyProjective_qG`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_15.hex_fb.Thm_AlgebraicGeometry_exists_isClosedImmersion_projSpace_pullback_of_isClosedImmersion
import Theorems.hex_d3.hex_de.Thm_WeilConjectures_TraceFormula_ModEll_PNHc_locallyProjective_of_closed
import Definitions.hex_9e.hex_f1.Def_WeilConjectures_TraceFormula_CorollaryPNHcGeom

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The projections of the graph correspondence are locally projective -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.ModEll.PNHc

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.ModEll.PNCd WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable (Ω : Type) [Field Ω] (n : ℕ)

lemma locallyProjective_qG : LocallyProjective Ω (qG Ω n) :=
  WeilConjectures.TraceFormula.ModEll.PNHc.locallyProjective_of_closed Ω (πS Ω n) (n + 1) (γG Ω n).imageι

lemma locallyProjective_pG : LocallyProjective Ω (pG Ω n) := by
  obtain ⟨K, σ, -, hσ, hσπ⟩ :=
    AlgebraicGeometry.exists_isClosedImmersion_projSpace_pullback_of_isClosedImmersion
      (ProjSpace.π Ω n) (ProjSpace.π Ω 1) n (𝟙 _) inferInstance (Category.id_comp _)
      1 (𝟙 _) inferInstance (Category.id_comp _)
  let r₁ := pullback.fst (ProjSpace.π Ω (n + 1)) (πS Ω n)
  let r₂ := pullback.snd (ProjSpace.π Ω (n + 1)) (πS Ω n)
  have hσπ' : σ ≫ ProjSpace.π Ω K = πS Ω n := hσπ
  let ψ : TT Ω n ⟶ pullback (ProjSpace.π Ω K) (ProjSpace.π Ω (n + 1)) :=
    pullback.lift (r₂ ≫ σ) r₁ (by rw [Category.assoc, hσπ', ← pullback.condition])
  have hψ₁ : ψ ≫ pullback.fst _ _ = r₂ ≫ σ := pullback.lift_fst _ _ _
  have hψ₂ : ψ ≫ pullback.snd _ _ = r₁ := pullback.lift_snd _ _ _
  have hsq : IsPullback ψ r₂ (pullback.fst (ProjSpace.π Ω K) (ProjSpace.π Ω (n + 1))) σ := by
    refine IsPullback.of_right ?_ hψ₁
      (IsPullback.of_hasPullback (ProjSpace.π Ω K) (ProjSpace.π Ω (n + 1))).flip
    rw [hψ₂, hσπ']
    exact IsPullback.of_hasPullback (ProjSpace.π Ω (n + 1)) (πS Ω n)
  have : IsClosedImmersion σ := hσ
  have : IsClosedImmersion ψ :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hsq.flip inferInstance
  have h := WeilConjectures.TraceFormula.ModEll.PNHc.locallyProjective_of_closed Ω (ProjSpace.π Ω (n + 1)) K ((γG Ω n).imageι ≫ ψ)
  rwa [Category.assoc, hψ₂] at h

variable (ℓ : ℕ)

end WeilConjectures.TraceFormula.ModEll.PNHc


