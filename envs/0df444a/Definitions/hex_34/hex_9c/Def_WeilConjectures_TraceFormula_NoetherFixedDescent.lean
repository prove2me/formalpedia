-- Prove2me | Definitions.hex_34.hex_9c.Def_WeilConjectures_TraceFormula_NoetherFixedDescent
-- name    : WeilConjectures_TraceFormula_NoetherFixedDescent
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:47:34.227508+00:00
-- url     : https://prove2.me/theorems/349cb7f3-6acc-467b-bdf6-2452020fa624
-- title:
--   The fixed field of an endomorphism of a field
-- statement:
--   For a field $K$ and a ring endomorphism $\varphi$ of $K$, `fixedField φ` is the subfield $\{a\in K:\varphi(a)=a\}$. If $K$ is a $k$-algebra and $\varphi$ fixes the image of $k$, `fixedFieldAlgebra` makes the fixed field a $k$-algebra.
-- source:
--   Auxiliary material of this formalization (field theory), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2f.hex_92.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The fixed field of an endomorphism of a field -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Noether

/-- The subfield of elements fixed by `φ`. -/
abbrev fixedField {K : Type} [Field K] (φ : K →+* K) : Subfield K :=
  RingHom.eqLocusField φ (RingHom.id K)

lemma mem_fixedField {K : Type} [Field K] (φ : K →+* K) (a : K) :
    a ∈ fixedField φ ↔ φ a = a := Iff.rfl

variable {k K : Type} [Field k] [Field K] [Algebra k K] (φ : K →+* K)
  (hφ : ∀ a : k, φ (algebraMap k K a) = algebraMap k K a)

/-- The `k`-algebra structure on the fixed field, when `φ` fixes `k`. -/
abbrev fixedFieldAlgebra : Algebra k (fixedField φ) :=
  ((algebraMap k K).codRestrict (fixedField φ) hφ).toAlgebra

end WeilConjectures.TraceFormula.Noether


