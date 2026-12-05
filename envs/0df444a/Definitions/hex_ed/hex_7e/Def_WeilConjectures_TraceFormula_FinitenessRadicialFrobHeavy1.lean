-- Prove2me | Definitions.hex_ed.hex_7e.Def_WeilConjectures_TraceFormula_FinitenessRadicialFrobHeavy1
-- name    : WeilConjectures_TraceFormula_FinitenessRadicialFrobHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:38:55.700567+00:00
-- url     : https://prove2.me/theorems/ed7e1d16-fbf9-5cec-af8e-687bdb20f074
-- title:
--   Étale-local lifting for finite radicial extensions
-- statement:
--   For a finite radicial extension of a domain, `EtaleLocalLiftHyp (specExt R B)` holds (`etaleLocalLiftHyp_of_isFiniteRadicialExt`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_70.hex_f4.Thm_WeilConjectures_TraceFormula_Finiteness_univEtaleLocalLiftHyp_of_isFiniteRadicialExt
import Definitions.hex_7a.hex_3e.Def_WeilConjectures_TraceFormula_FinitenessRadicialFrob

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Étale-local lifting for finite radicial extensions -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable (p : ℕ) [Fact p.Prime]

variable {p}

variable (p)

variable {p}

theorem etaleLocalLiftHyp_of_isFiniteRadicialExt {R B : Type} [CommRing R] [IsDomain R]
    [CommRing B] [Algebra R B] (hE : IsFiniteRadicialExt R B (ringExpChar R)) :
    EtaleLocalLiftHyp (specExt R B) :=
  WeilConjectures.TraceFormula.Finiteness.univEtaleLocalLiftHyp_of_isFiniteRadicialExt hE (𝟙 _) (specExt R B) (𝟙 _)
    (IsPullback.of_horiz_isIso ⟨by simp⟩)

end WeilConjectures.TraceFormula.Finiteness


