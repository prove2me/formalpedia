-- Prove2me | Definitions.hex_0f.hex_16.Def_WeilConjectures_PoincareDuality_FiniteEtalePushHeavy3
-- name    : WeilConjectures_PoincareDuality_FiniteEtalePushHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T17:27:23.770226+00:00
-- url     : https://prove2.me/theorems/0f165bb3-5618-534b-b2ed-f18009da19dd
-- title:
--   Compactly supported cohomology along a finite map
-- statement:
--   `hcPushEquiv`: $H^r(X,j_!f'_*F)\cong H^r(X'',j''_!F)$; `trStep1` the induced trace on $X''$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_79.hex_eb.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidPushHeavy
import Definitions.hex_4c.hex_39.Def_WeilConjectures_PoincareDuality_FiniteEtalePush

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compactly supported cohomology along a finite map -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.FinPush

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] shriek_pfl

section Natural

open TraceFormula.Finiteness

variable {U Z X X'' : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (i : Z ⟶ X)
  [IsEmpty ↑(pullback j i)] (hcov : ∀ x : X, x ∈ Set.range j ∨ x ∈ Set.range i)
  (f : X'' ⟶ X) [IsFinite f]

end Natural

section Hc

variable {X X'' D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i] (f : X'' ⟶ X) [IsFinite f]

/-- `H^r(X, j_! f'_* F) ≅ H^r(X'', j''_! F)` for a finite `f`. -/
def hcPushEquiv (F : SmallEtaleAbelianSheaf (pullback (jCompl i) f)) (r : ℕ) :
    SmallEtaleCohomology X ((shriek (jCompl i)).obj
        ((smallEtalePushforward (pullback.fst (jCompl i) f)).obj F)) r ≃+
      SmallEtaleCohomology X'' ((shriek (pullback.snd (jCompl i) f)).obj F) r :=
  (hIso (TraceFormula.Finiteness.shriekPushforwardIso (jCompl i) i (openCompl_cover i) f F) r).trans
    (HFiniteEquiv f _ r)

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

end Hc

section Cup

variable (ℓ : ℕ) [Fact ℓ.Prime] {X X'' D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i]
  (f : X'' ⟶ X) [IsFinite f] [Etale (pullback.fst (jCompl i) f)]
  [IsFinite (pullback.fst (jCompl i) f)]
  (e : shriek (pullback.fst (jCompl i) f) ≅ smallEtalePushforward (pullback.fst (jCompl i) f))

end Cup

section Open

variable (ℓ : ℕ) [Fact ℓ.Prime] {X X'' D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i]
  (f : X'' ⟶ X)

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

end Open

section Step1

variable (ℓ : ℕ) [Fact ℓ.Prime] {X X'' D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i]
  (f : X'' ⟶ X) [IsFinite f] [Etale (pullback.fst (jCompl i) f)]
  [IsFinite (pullback.fst (jCompl i) f)]
  (e : shriek (pullback.fst (jCompl i) f) ≅ smallEtalePushforward (pullback.fst (jCompl i) f))

/-- The trace on `X''` induced by a trace on `X`. -/
def trStep1 (n : ℕ)
    (Tr : SmallEtaleCohomology X ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) n
      →+ QlZl ℓ) :
    SmallEtaleCohomology X'' ((shriek (jCompl (pullback.fst f i))).obj
      (qSh ℓ (openCompl (pullback.fst f i)).toScheme)) n →+ QlZl ℓ :=
  ((Tr.comp (Sheaf.H.map ((shriek (jCompl i)).map (epsQ ℓ (pullback.fst (jCompl i) f) e)) n)).comp
    ((hcPushEquiv i f (qSh ℓ (pullback (jCompl i) f)) n).symm.toAddMonoidHom.comp
      (hcOpenEquiv i f (qSh ℓ (pullback (jCompl i) f)) n).symm.toAddMonoidHom)).comp
    (hIso (asIso ((shriek (jCompl (pullback.fst f i))).map ((Tφ i f).map (constIso (phiOpen i f).hom (qAb ℓ)).inv ≫
      (adjOpen i f).counit.app (qSh ℓ (openCompl (pullback.fst f i)).toScheme)))) n).symm.toAddMonoidHom

end Step1

end WeilConjectures.PoincareDuality.FinPush


