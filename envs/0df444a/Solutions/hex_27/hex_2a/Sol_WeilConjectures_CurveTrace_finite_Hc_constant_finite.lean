-- Prove2me | solution 1 for WeilConjectures.CurveTrace.finite_Hc_constant_finite
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:45:06.404675+00:00
-- url     : https://prove2.me/submissions/f5e60d70-c31a-44c4-81ae-838585921096

import Mathlib
import Theorems.hex_b3.hex_2f.Thm_WeilConjectures_CurveTrace_finite_H_of_finite_coefficients
import Theorems.hex_91.hex_f5.Thm_WeilConjectures_CurveTrace_finite_Hc
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.finite_Hc_constant_finite`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency.types false

variable {X Z : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ c)]

include c in

/-- Compactly supported cohomology of an open curve with finite coefficients is finite -/
theorem _root_.solution (n : ℕ) (hn : (n : k) ≠ 0)
    (M : Ab.{1}) [Finite (ToType M)] (hM : ∀ m : ToType M, n • m = 0) (q : ℕ) :
    Finite (Hc i (const X M) q) := by
  have := shriek_preservesHomology (jCompl i) i (openCompl_cover i)
  have := shriek_preservesFiniteLimits (jCompl i) i (openCompl_cover i)
  let E := constantSheaf (smallEtaleSiteTopology X) Ab.{1} ⋙
    restr (jCompl i) ⋙ shriek (jCompl i)
  change Finite ((E.obj M).H q)
  apply finite_H_of_finite_coefficients E n (fun ℓ hℓ hdvd q => ?_) M inferInstance hM q
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hℓk : (ℓ : k) ≠ 0 := by
    intro hz
    obtain ⟨m, hm⟩ := hdvd
    apply hn
    rw [hm, Nat.cast_mul, hz, zero_mul]
  exact finite_Hc c i ℓ hℓk q

end WeilConjectures.CurveTrace
end

end
