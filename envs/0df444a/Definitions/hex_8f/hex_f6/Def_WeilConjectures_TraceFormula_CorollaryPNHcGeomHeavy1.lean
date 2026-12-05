-- Prove2me | Definitions.hex_8f.hex_f6.Def_WeilConjectures_TraceFormula_CorollaryPNHcGeomHeavy1
-- name    : WeilConjectures_TraceFormula_CorollaryPNHcGeomHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:01:47.190458+00:00
-- url     : https://prove2.me/theorems/8ff65d7d-23cb-518b-ae35-f3169fa893b5
-- title:
--   The graph correspondence restricts to isomorphisms over the charts
-- statement:
--   The squares formed by `γG` (corestricted to its image), `pG`, `qG` and the open inclusions of `DL` and `VL` are pullback squares (`isPullback_pG`, `isPullback_qG`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_11.hex_dc.Thm_WeilConjectures_TraceFormula_ModEll_PNHc_isPullback_toImage
import Definitions.hex_9e.hex_f1.Def_WeilConjectures_TraceFormula_CorollaryPNHcGeom

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The graph correspondence restricts to isomorphisms over the charts -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.ModEll.PNHc

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.ModEll.PNCd WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable (Ω : Type) [Field Ω] (n : ℕ)

lemma isPullback_pG :
    IsPullback (γG Ω n).toImage (𝟙 _) (pG Ω n) (DL Ω n).ι :=
  WeilConjectures.TraceFormula.ModEll.PNHc.isPullback_toImage (γG Ω n) (pullback.fst _ _) (DL Ω n) (𝟙 _) (hγ₁ Ω n)

lemma isPullback_qG :
    IsPullback (γG Ω n).toImage (chartIso Ω n).hom (qG Ω n) (VL Ω n).ι :=
  WeilConjectures.TraceFormula.ModEll.PNHc.isPullback_toImage (γG Ω n) (pullback.snd _ _) (VL Ω n) (chartIso Ω n).hom (hγ₂ Ω n)

variable (ℓ : ℕ)

end WeilConjectures.TraceFormula.ModEll.PNHc


