-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.qfConst_nativeApp_precomp_two
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T00:10:11.56618+00:00
-- url     : https://prove2.me/submissions/716e5b9c-cabc-4f7d-bc04-24bd72600a66

import Mathlib
import Theorems.hex_d9.hex_b5.Thm_WeilConjectures_PoincareDuality_TraceFK_qfConst_nativeApp_precomp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.qfConst_nativeApp_precomp_two`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

/-- Reading of the constant trace under two precompositions -/
theorem _root_.solution
    {U P Y : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y)
    [IsOpenImmersion j] [IsFinite p]
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] (A : Ab.{1})
    {X Z : SmallEtaleAbelianSheaf Y}
    (a : X ⟶ Z)
    (b : Z ⟶ (higherDirectImage p 0).obj ((shriek j).obj (const U A))) :
    a ≫ b ≫ (qfTraceConst (openFiniteModel j p)).app A =
      a ≫ b ≫ (higherDirectImage p 0).map ((shriek j).map (constIso (j ≫ p) A).inv) ≫
        (qfTrace (openFiniteModel j p)).app (const Y A) := by
  exact congrArg (fun f ↦ a ≫ f) (qfConst_nativeApp_precomp j p A b)

end WeilConjectures.PoincareDuality.TraceFK
end

end
