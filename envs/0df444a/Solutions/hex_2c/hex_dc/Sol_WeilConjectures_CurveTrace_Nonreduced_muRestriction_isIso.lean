-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.muRestriction_isIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:49:09.454823+00:00
-- url     : https://prove2.me/submissions/b50232ee-26c1-4f5a-b3e3-e0a3bb69e310

import Mathlib
import Definitions.hex_2b.hex_74.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveReduction
import Theorems.hex_af.hex_23.Thm_WeilConjectures_PoincareDuality_TraceFK_chartMuFlat_isIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.muRestriction_isIso`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Nonreduced

open WeilConjectures.PoincareDuality.TraceFK (chartMuFlat_isIso)

/-- Restriction of $\mu_n$ along any morphism of schemes over an algebraically closed field is an isomorphism -/
theorem _root_.solution
    {k : Type} [hk : Field k] [hAlg : IsAlgClosed k] {Y T : Scheme.{0}}
    (f : T ⟶ Y) (c : Y ⟶ Spec (.of k))
    (n : ℕ) [hnz : NeZero n] (hn : (n : k) ≠ 0) :
    IsIso (muRestriction f n) := by
  have : NeZero (n : k) := ⟨hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k n
  exact chartMuFlat_isIso f c n hζ

end WeilConjectures.CurveTrace.Nonreduced
end

end
