-- Prove2me | Definitions.hex_71.hex_7b.Def_WeilConjectures_Etale_TraceFlatCompositionRationalWeight
-- name    : WeilConjectures_Etale_TraceFlatCompositionRationalWeight
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:13:43.953158+00:00
-- url     : https://prove2.me/theorems/717bf06c-63de-5899-904c-79ee9a946f11
-- title:
--   Residue fields of a surjection onto a field
-- statement:
--   For a surjective ring map $R\to K$ onto a field, `residueEquivOfSurjective` identifies the residue field at its kernel with $K$ (private).
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Residue fields of a surjection onto a field -/

noncomputable section

open scoped TensorProduct

namespace WeilConjectures.Etale.TraceFlat

/-- The residue field at the kernel of a surjection onto a field is that field. -/
private def residueEquivOfSurjective {R K : Type} [CommRing R] [Field K]
    [Algebra R K] (hs : Function.Surjective (algebraMap R K)) :
    letI := RingHom.ker_isPrime (algebraMap R K)
    (RingHom.ker (algebraMap R K)).ResidueField ≃ₐ[R] K := by
  letI := RingHom.ker_isPrime (algebraMap R K)
  let p := RingHom.ker (algebraMap R K)
  let f := Algebra.ofId R K
  let u : p.primeCompl ≤ (IsUnit.submonoid K).comap (algebraMap R K) := by
    intro r hr
    exact isUnit_iff_ne_zero.mpr hr
  let e := Ideal.ResidueField.liftₐ p f le_rfl u
  refine AlgEquiv.ofBijective e ⟨e.injective, ?_⟩
  intro k
  obtain ⟨r, rfl⟩ := hs k
  exact ⟨algebraMap R p.ResidueField r, e.commutes r⟩

end WeilConjectures.Etale.TraceFlat


