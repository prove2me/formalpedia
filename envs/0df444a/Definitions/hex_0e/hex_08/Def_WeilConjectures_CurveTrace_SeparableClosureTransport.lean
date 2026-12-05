-- Prove2me | Definitions.hex_0e.hex_08.Def_WeilConjectures_CurveTrace_SeparableClosureTransport
-- name    : WeilConjectures_CurveTrace_SeparableClosureTransport
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T12:28:52.090806+00:00
-- url     : https://prove2.me/theorems/0e089025-dd29-44ca-b794-f41cd9c344a1
-- title:
--   A ring isomorphism of fields extends to their separable closures
-- statement:
--   Let $K,E$ be fields and $e:K\cong E$ a ring isomorphism. There is a ring isomorphism $f:K^{\mathrm{sep}}\cong E^{\mathrm{sep}}$ between the separable closures with $f(x)=e(x)$ for $x\in K$. The definition returns such an $f$ together with this property; $f$ is a choice and is not unique.
--
--   **Formalization Note.** Fields live in `Type`; $K^{\mathrm{sep}}$ is Mathlib's `SeparableClosure K`, and $f$ comes from the uniqueness of separable closures, `IsSepClosure.equiv`.
-- source:
--   Standard: uniqueness of the separable closure up to isomorphism (Mathlib, `IsSepClosure.equiv`). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.FieldTheory.IsSepClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A ring isomorphism of fields extends to their separable closures -/

noncomputable section

namespace WeilConjectures.CurveTrace

variable {K E : Type} [Field K] [Field E]

/-- A ring isomorphism between separable closures extending a ring isomorphism `e : K ≃+* E`. -/
def separableClosureTransport (e : K ≃+* E) :
    {f : SeparableClosure K ≃+* SeparableClosure E //
      ∀ x, f (algebraMap K (SeparableClosure K) x) =
        algebraMap E (SeparableClosure E) (e x)} := by
  letI : Algebra K (SeparableClosure E) :=
    ((algebraMap E (SeparableClosure E)).comp e.toRingHom).toAlgebra
  have hs : Algebra.IsSeparable K (SeparableClosure E) :=
    Algebra.IsSeparable.of_equiv_equiv e.symm (RingEquiv.refl (SeparableClosure E)) (by
      ext x
      exact congrArg Subtype.val
        (congrArg (algebraMap E (SeparableClosure E)) (e.apply_symm_apply x)))
  letI : IsSepClosure K (SeparableClosure E) := ⟨inferInstance, hs⟩
  let f := IsSepClosure.equiv K (SeparableClosure K) (SeparableClosure E)
  exact ⟨f.toRingEquiv, fun x => f.commutes x⟩

end WeilConjectures.CurveTrace


