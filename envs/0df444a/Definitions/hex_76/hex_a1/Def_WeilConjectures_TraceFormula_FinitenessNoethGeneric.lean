-- Prove2me | Definitions.hex_76.hex_a1.Def_WeilConjectures_TraceFormula_FinitenessNoethGeneric
-- name    : WeilConjectures_TraceFormula_FinitenessNoethGeneric
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:18:57.468929+00:00
-- url     : https://prove2.me/theorems/76a140bc-4a0c-553f-ab5a-57e7e66be3c7
-- title:
--   Localization of a finite radicial extension
-- statement:
--   A finite radicial extension $R\to B$ of exponent $p$ stays so after inverting $c\in R$ (`IsFiniteRadicialExt.away`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_68.hex_81.Def_WeilConjectures_TraceFormula_FinitenessDevissageMain

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Localization of a finite radicial extension -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.JShriek
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency.types false

section Radicial

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

theorem IsFiniteRadicialExt.away {p : ℕ} (hE : IsFiniteRadicialExt R B p) (c : R) :
    letI := (Localization.awayMap (algebraMap R B) c).toAlgebra
    IsFiniteRadicialExt (Localization.Away c) (Localization.Away (algebraMap R B c)) p := by
  letI := (Localization.awayMap (algebraMap R B) c).toAlgebra
  obtain ⟨hfin, hinj, hpow⟩ := hE
  refine ⟨?_, ?_, fun x ↦ ?_⟩
  · exact RingHom.localization_away_map_finite R B _ _ (algebraMap R B) c
      (RingHom.finite_algebraMap.mpr hfin)
  · exact Localization.awayMap_injective_iff.mpr fun a ha ↦
      ⟨0, by rw [pow_zero, one_mul]; exact hinj (ha.trans (map_zero _).symm)⟩
  · obtain ⟨⟨y, _, m, rfl⟩, rfl⟩ := IsLocalization.mk'_surjective
      (Submonoid.powers (algebraMap R B c)) x
    obtain ⟨n, z, hz⟩ := hpow y
    refine ⟨n, IsLocalization.mk' (Localization.Away c) z
      (⟨c ^ (m * p ^ n), _, rfl⟩ : Submonoid.powers c), ?_⟩
    change Localization.awayMap (algebraMap R B) c _ = _
    rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_mk',
      ← IsLocalization.mk'_pow]
    congr 1; first | exact hz | (ext1; simp [pow_mul])

end Radicial

end WeilConjectures.TraceFormula.Finiteness


