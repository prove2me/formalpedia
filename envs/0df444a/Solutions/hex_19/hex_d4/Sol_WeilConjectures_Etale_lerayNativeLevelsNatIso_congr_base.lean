-- Prove2me | solution 1 for WeilConjectures.Etale.lerayNativeLevelsNatIso_congr_base
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T00:10:07.341729+00:00
-- url     : https://prove2.me/submissions/a3323005-2ef6-41cc-b661-6f020430ca19

import Mathlib
import Definitions.hex_79.hex_4a.Def_WeilConjectures_PoincareDuality_TraceFKLerayNativeLevelsHeavy
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayNativeLevelsNatIso_congr_base`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

/-- The Leray composition isomorphism does not depend on the presentation of the structure map to the base field -/
theorem _root_.solution {K : Type} [Field K] {hK : PerfectField K}
    {X Y S P Q M : Scheme.{0}} (w w' : S ⟶ Spec (.of K)) (hw : w = w')
    (j : X ⟶ P) {hj : IsOpenImmersion j} (p : P ⟶ S) {hp' : IsProper p}
    (k : Y ⟶ Q) {hk : IsOpenImmersion k} (q : Q ⟶ S) {hq' : IsProper q}
    (i : X ⟶ M) {hi : IsOpenImmersion i} (r : M ⟶ Y) {hr' : IsProper r}
    {hpw : LocallyOfFiniteType (p ≫ w)} {hqw : LocallyOfFiniteType (q ≫ w)}
    {hpw' : LocallyOfFiniteType (p ≫ w')} {hqw' : LocallyOfFiniteType (q ≫ w')}
    {hX : TopologicalSpace.NoetherianSpace X} {hSn : IsLocallyNoetherian S}
    {hYn : IsLocallyNoetherian Y}
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) (d e ℓ : ℕ) {hℓ : Fact ℓ.Prime}
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d)
    (he : ∀ y : Y, topologicalKrullDim ↥((i ≫ r).base ⁻¹' {y}) ≤ e)
    (hY : IsUnit (ℓ : Γ(Y, ⊤))) (hS : IsUnit (ℓ : Γ(S, ⊤))) :
    @lerayNativeLevelsNatIso K _ hK X Y S P Q M w j hj p hp' k hk q hq' i hi r hr' hpw hqw hX hSn
        hYn hp hq hr h d e ℓ hℓ hd he hY hS =
      @lerayNativeLevelsNatIso K _ hK X Y S P Q M w' j hj p hp' k hk q hq' i hi r hr' hpw' hqw' hX
        hSn hYn hp hq hr h d e ℓ hℓ hd he hY hS := by
  subst hw
  rfl

end WeilConjectures.Etale
end

end
