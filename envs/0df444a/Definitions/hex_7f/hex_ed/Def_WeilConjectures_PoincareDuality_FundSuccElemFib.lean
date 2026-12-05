-- Prove2me | Definitions.hex_7f.hex_ed.Def_WeilConjectures_PoincareDuality_FundSuccElemFib
-- name    : WeilConjectures_PoincareDuality_FundSuccElemFib
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:39:40.14185+00:00
-- url     : https://prove2.me/theorems/7fed63bb-4236-5768-930b-fe31a6238b34
-- title:
--   Étale ring maps are quasi-finite
-- statement:
--   Étale ring maps are quasi-finite.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_87.hex_e2.Def_WeilConjectures_TraceFormula_FinitenessNormalHyp
import Definitions.hex_98.hex_89.Def_WeilConjectures_TraceFormula_FinitenessNormalNagataField

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Étale ring maps are quasi-finite -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.PoincareDuality.FundSucc

open WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib

theorem _root_.RingHom.Etale.quasiFinite {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : f.Etale) : f.QuasiFinite := by
  algebraize [f]
  show Algebra.QuasiFinite R S
  infer_instance

instance (priority := low) locallyQuasiFinite_of_etale {X Y : Scheme.{0}} (f : X ⟶ Y) [Etale f] :
    LocallyQuasiFinite f := by
  rw [HasRingHomProperty.iff_appLE (P := @LocallyQuasiFinite)]
  intro U V e
  exact (HasRingHomProperty.appLE (P := @Etale) f ‹_› U V e).quasiFinite


