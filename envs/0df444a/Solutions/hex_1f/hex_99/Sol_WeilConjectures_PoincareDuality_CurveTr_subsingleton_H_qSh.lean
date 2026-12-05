-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.CurveTr.subsingleton_H_qSh
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:28:57.432019+00:00
-- url     : https://prove2.me/submissions/23975c8b-fc59-435d-abbc-10497d06be05

import Mathlib
import Definitions.hex_71.hex_2f.Def_WeilConjectures_Etale_CurveSystemsHeavy1
import Definitions.hex_af.hex_30.Def_WeilConjectures_PoincareDuality_CurveTraceAuxHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.CurveTr.subsingleton_H_qSh`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.CurveTr

open WeilConjectures.Etale WeilConjectures.TraceFormula.Assembly WeilConjectures.PoincareDuality.ExtQ

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Curve

variable {K : Type}
  [Field K]
  [IsAlgClosed K]
  {Cb : Scheme.{0}}
  [IsIntegral Cb]
  (c : Cb ⟶ Spec (.of K))
  [IsProper c]
  [SmoothOfRelativeDimension 1 c]
  {ℓ}
  (hℓ : (ℓ : K) ≠ 0)
  {ζ : ℕ → K}
  (hζ : ∀ ν, IsPrimitiveRoot (ζ ν) (ℓ ^ (ν + 1)))

include c hℓ hζ in

/-- Cohomology of a curve vanishes above degree two -/
theorem _root_.solution (q : ℕ) : Subsingleton ((qSh ℓ Cb).H (q + 3)) := by
  have := isNoetherian_curve c
  haveI := preserves_H ℓ Cb (q + 3)
  have hc := isColimitOfPreserves
    (Hq Cb (q + 3)) (isColimitQSh ℓ Cb)
  have h0 : ∀ z : (qSh ℓ Cb).H (q + 3), z = 0 := by
    intro z
    obtain ⟨ν, y, hy⟩ := Concrete.isColimit_exists_rep _ hc z
    have hs : Subsingleton (Hfin ℓ Cb ν (q + 3)) :=
      subsingleton_Hfin c ℓ hℓ hζ (q + 3) (by omega) ν
    have hy0 : y = 0 := hs.elim _ _
    rw [← hy, hy0]
    exact map_zero _
  exact ⟨fun a b ↦ (h0 a).trans (h0 b).symm⟩

end Curve

end WeilConjectures.PoincareDuality.CurveTr
end

end
