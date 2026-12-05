-- Prove2me | Definitions.hex_c2.hex_c8.Def_WeilConjectures_PoincareDuality_CurveDualityTrace
-- name    : WeilConjectures_PoincareDuality_CurveDualityTrace
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T17:27:33.53246+00:00
-- url     : https://prove2.me/theorems/c2c83b8d-9607-5a74-8aa8-da6480c5ca44
-- title:
--   Constant sheaves along a finite base change of the boundary
-- statement:
--   For a finite $f:X'\to X$: `kap M` and `muM M` identify restrictions and pullbacks of constant sheaves to the preimage of $U$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_51.hex_a3.Def_WeilConjectures_PoincareDuality_CurveDualityAux
import Definitions.hex_4c.hex_39.Def_WeilConjectures_PoincareDuality_FiniteEtalePush
import Definitions.hex_de.hex_9c.Def_WeilConjectures_PoincareDuality_RelDuality

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Constant sheaves along a finite base change of the boundary -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.TrC2

open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FinPush WeilConjectures.PoincareDuality.ExtQ

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Transport

variable {X X'' D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i] (f : X'' ⟶ X) [IsFinite f]
  [AlgebraicGeometry.Etale (pullback.fst (jCompl i) f)] [IsFinite (pullback.fst (jCompl i) f)]

/-- The restriction of the constant sheaf to the preimage of `U`, as a constant sheaf. -/
abbrev kap (M : Ab.{1}) : (restr (pullback.fst (jCompl i) f)).obj (const (openCompl i).toScheme M) ≅
    const (pullback (jCompl i) f) M :=
  (restrIsoPullback (pullback.fst (jCompl i) f)).app _ ≪≫ constIso (pullback.fst (jCompl i) f) M

/-- The comparison of constant sheaves on the preimage of `U`. -/
abbrev muM (M : Ab.{1}) : (Tφ i f).obj (const (pullback (jCompl i) f) M) ⟶
    const (openCompl (pullback.fst f i)).toScheme M :=
  (constIso (phiOpen i f).inv M).hom

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

end Transport

section C2

variable {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]

end C2

end WeilConjectures.PoincareDuality.TrC2


