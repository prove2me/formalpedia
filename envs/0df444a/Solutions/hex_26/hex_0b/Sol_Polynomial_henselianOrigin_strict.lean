-- Prove2me | solution 1 for Polynomial.henselianOrigin_strict
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:29:05.77518+00:00
-- url     : https://prove2.me/submissions/167d83f4-7071-4bed-9c9e-5bd7330e3bc2

import Mathlib
import Definitions.hex_b7.hex_a5.Def_WeilConjectures_ArtinApprox_AlgPSUnivHeavy3
import Theorems.hex_e6.hex_01.Thm_Polynomial_henselianOrigin_residue_isSepClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Polynomial.henselianOrigin_strict`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
universe u
open IsLocalRing
open WeilConjectures.Etale.Henselization
namespace Polynomial

/-- $R\langle t\rangle$ is strictly henselian -/
theorem _root_.solution
    (R : Type u) [CommRing R] [IsLocalRing R] [IsSepClosed (ResidueField R)] :
    HenselianLocalRing (henselianOrigin R) ∧
      IsSepClosed (ResidueField (henselianOrigin R)) := by
  exact ⟨inferInstance, henselianOrigin_residue_isSepClosed R⟩

end Polynomial
end

end
