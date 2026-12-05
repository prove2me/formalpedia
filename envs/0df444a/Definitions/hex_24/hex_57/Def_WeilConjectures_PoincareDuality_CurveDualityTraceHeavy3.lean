-- Prove2me | Definitions.hex_24.hex_57.Def_WeilConjectures_PoincareDuality_CurveDualityTraceHeavy3
-- name    : WeilConjectures_PoincareDuality_CurveDualityTraceHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T17:59:58.241788+00:00
-- url     : https://prove2.me/theorems/24570e0d-bd86-55b5-89e2-7452aae6a863
-- title:
--   Trace on compactly supported cohomology along a finite map
-- statement:
--   `PsiM M n`: the induced map $H^n(X'',j''_!M)\to H^n(X,j_!M)$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b8.hex_93.Def_WeilConjectures_PoincareDuality_CurveDualityTraceHeavy1
import Definitions.hex_ae.hex_27.Def_WeilConjectures_PoincareDuality_CurveDualityTraceHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Trace on compactly supported cohomology along a finite map -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.TrC2

open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FinPush WeilConjectures.PoincareDuality.ExtQ

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Transport

variable {X X'' D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i] (f : X'' ⟶ X) [IsFinite f]
  [AlgebraicGeometry.Etale (pullback.fst (jCompl i) f)] [IsFinite (pullback.fst (jCompl i) f)]

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

/-- The trace map on compactly supported cohomology along a finite map. -/
def PsiM (M : Ab.{1}) (n : ℕ) :
    SmallEtaleCohomology X'' ((shriek (jCompl (pullback.fst f i))).obj
      (const (openCompl (pullback.fst f i)).toScheme M)) n →+
    SmallEtaleCohomology X ((shriek (jCompl i)).obj (const (openCompl i).toScheme M)) n :=
  (Sheaf.H.map ((shriek (jCompl i)).map (epsM i f M)) n).comp (PhiM i f M n).symm.toAddMonoidHom

end Transport

section C2

variable {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]

end C2

end WeilConjectures.PoincareDuality.TrC2


