-- Prove2me | Definitions.hex_fb.hex_62.Def_WeilConjectures_Etale_ShriekBaseChangePlusPasteVertDefs
-- name    : WeilConjectures_Etale_ShriekBaseChangePlusPasteVertDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T08:24:54.662924+00:00
-- url     : https://prove2.me/theorems/fb629b06-1452-537b-a52e-b9316abe7fd5
-- title:
--   Extension by zero along an étale morphism preserves finite limits (local instance)
-- statement:
--   For an étale morphism $j$ of schemes (universe $0$), extension by zero $j_!$ (`shriek j`) on abelian sheaves of the small étale sites preserves finite limits (`o3bc5fgSolShriekLimits`).
--
--   **Formalization Note.** A `local instance` is active only in its own file: files that need it reactivate it with `attribute [local instance]`. It is kept in a file of its own so that these files can import it.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $j_!$ is an exact functor, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_95.hex_81.Def_WeilConjectures_Etale_RestrBaseChangeIso
import Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero along an étale morphism preserves finite limits (local instance) -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Homological




set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Homological

open WeilConjectures.CurveTrace.FrameClass.DerivedLocal (derivedNatIso derivedCompIso)

section Collage

variable {A B C A' B' C' : Type*} [Category* A] [Category* B] [Category* C] [Category* A']
  [Category* B'] [Category* C'] [Abelian A] [Abelian B] [Abelian C] [Abelian A'] [Abelian B']
  [Abelian C'] [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  [HasDerivedCategory A'] [HasDerivedCategory B'] [HasDerivedCategory C']
  {J : A ⥤ B} {K : B ⥤ C} {JK : A ⥤ C} {J' : A' ⥤ B'} {K' : B' ⥤ C'} {JK' : A' ⥤ C'}
  {u : A ⥤ A'} {p : B ⥤ B'} {x : C ⥤ C'}
  [J.Additive] [K.Additive] [JK.Additive] [J'.Additive] [K'.Additive] [JK'.Additive]
  [u.Additive] [p.Additive] [x.Additive]
  [PreservesFiniteLimits J] [PreservesFiniteColimits J] [PreservesFiniteLimits K]
  [PreservesFiniteColimits K] [PreservesFiniteLimits JK] [PreservesFiniteColimits JK]
  [PreservesFiniteLimits J'] [PreservesFiniteColimits J'] [PreservesFiniteLimits K']
  [PreservesFiniteColimits K'] [PreservesFiniteLimits JK'] [PreservesFiniteColimits JK']
  [PreservesFiniteLimits u] [PreservesFiniteColimits u] [PreservesFiniteLimits p]
  [PreservesFiniteColimits p] [PreservesFiniteLimits x] [PreservesFiniteColimits x]

end Collage

section Symetrie

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]

end Symetrie

end WeilConjectures.Homological

namespace WeilConjectures.Etale

open WeilConjectures.CurveTrace.FrameClass.DerivedLocal (derivedNatIso derivedCompIso)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance o3bc5fgSolShriekLimits {X Y : Scheme.{0}} (j : X ⟶ Y) [Etale j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j


section Faisceaux

variable {U P X U' P' X' : Scheme.{0}} {j : U ⟶ P} [IsOpenImmersion j] {jP : P ⟶ X}
  [IsOpenImmersion jP] {j' : U' ⟶ P'} [IsOpenImmersion j'] {jP' : P' ⟶ X'} [IsOpenImmersion jP']
  {vU : U' ⟶ U} {vP : P' ⟶ P} {vX : X' ⟶ X}

end Faisceaux

end WeilConjectures.Etale


