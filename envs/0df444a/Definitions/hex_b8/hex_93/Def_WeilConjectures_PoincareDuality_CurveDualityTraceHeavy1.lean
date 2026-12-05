-- Prove2me | Definitions.hex_b8.hex_93.Def_WeilConjectures_PoincareDuality_CurveDualityTraceHeavy1
-- name    : WeilConjectures_PoincareDuality_CurveDualityTraceHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T17:55:52.521245+00:00
-- url     : https://prove2.me/theorems/b893252d-46cb-52c8-a957-4699585021bd
-- title:
--   Compactly supported cohomology along a finite map
-- statement:
--   `PhiM M n`: $H^n(X,j_!f_*M)\cong H^n(X',j'_!M)$ for the constant sheaf $M$ on the preimage of $U$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0f.hex_16.Def_WeilConjectures_PoincareDuality_FiniteEtalePushHeavy3
import Definitions.hex_c2.hex_c8.Def_WeilConjectures_PoincareDuality_CurveDualityTrace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compactly supported cohomology along a finite map -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.TrC2

open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FinPush WeilConjectures.PoincareDuality.ExtQ

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Transport

variable {X X'' D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i] (f : X'' ⟶ X) [IsFinite f]
  [AlgebraicGeometry.Etale (pullback.fst (jCompl i) f)] [IsFinite (pullback.fst (jCompl i) f)]

/-- `Hⁿ(X, j_! f_* M) ≅ Hⁿ(X', j'_! M)` for a finite map `f`. -/
def PhiM (M : Ab.{1}) (n : ℕ) :
    SmallEtaleCohomology X ((shriek (jCompl i)).obj ((smallEtalePushforward
      (pullback.fst (jCompl i) f)).obj (const (pullback (jCompl i) f) M))) n ≃+
    SmallEtaleCohomology X'' ((shriek (jCompl (pullback.fst f i))).obj
      (const (openCompl (pullback.fst f i)).toScheme M)) n :=
  ((hcPushEquiv i f _ n).trans (hcOpenEquiv i f _ n)).trans
    (hIso (asIso ((shriek (jCompl (pullback.fst f i))).map (muM i f M))) n)

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

end Transport

section C2

variable {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]

end C2

end WeilConjectures.PoincareDuality.TrC2


