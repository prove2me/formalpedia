-- Prove2me | solution 1 for WeilConjectures.Etale.RfShriek.vanishing
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:51:10.714035+00:00
-- url     : https://prove2.me/submissions/59e509da-15a7-4f17-90c0-22935309d036

import Mathlib
import Definitions.hex_10.hex_73.Def_WeilConjectures_Etale_RfShriek
import Theorems.hex_6c.hex_ee.Thm_WeilConjectures_Etale_RfShriek_vanishing_proj

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.RfShriek.vanishing`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

universe u

namespace WeilConjectures.Etale.RfShriek

open WeilConjectures.Etale

variable {U P S : Scheme.{u}} (j : U ⟶ P) [IsOpenImmersion j] (fbar : P ⟶ S)

/-- Vanishing of $R^q\bar f_*j_!$ above twice the fibre dimension -/
theorem _root_.solution {U P S : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (fbar : P ⟶ S)
    [IsLocallyNoetherian S] [IsProper fbar] (K : Type) [Field K] [PerfectField K]
    (hproj : TraceFormula.Additivity.LocallyProjective K fbar) (d : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((j ≫ fbar).base ⁻¹' {s}) ≤ d)
    (ℓ : ℕ) (hℓ : IsUnit (ℓ : Γ(S, ⊤))) (F : SmallEtaleAbelianSheaf U)
    (hN : ∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) (q : ℕ) (hq : 2 * d < q) :
    IsZero ((higher j fbar q).obj F) :=

  vanishing_proj j fbar K hproj d hd ℓ hℓ F hN q hq

end WeilConjectures.Etale.RfShriek
end

end
