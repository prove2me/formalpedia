-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.injective_of_map_one_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:16:19.631822+00:00
-- url     : https://prove2.me/submissions/92c3b461-034a-45dd-b6b9-11fe13280b7b

import Mathlib
import Definitions.hex_54.hex_c8.Def_WeilConjectures_Etale_RootsOfUnity

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.injective_of_map_one_ne_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

/-- A map from Z/ℓ not killing 1 is injective -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {A : Ab.{1}} (f : ZN.{0} ℓ ⟶ A)
    (hf : f (ULift.up 1) ≠ 0) : Function.Injective f := by
  refine (injective_iff_map_eq_zero f.hom).2 fun x hx ↦ ?_
  have hx' : x = x.down.val • ULift.up (1 : ZMod ℓ) := by
    apply ULift.ext
    change x.down = x.down.val • (1 : ZMod ℓ)
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  have hℓ1 : ℓ • f (ULift.up 1) = 0 := by
    rw [← map_nsmul]
    have : ℓ • (ULift.up (1 : ZMod ℓ)) = (0 : ToType (ZN.{0} ℓ)) := by
      apply ULift.ext
      change ℓ • (1 : ZMod ℓ) = 0
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_self]
    rw [this, map_zero]
  have hord : addOrderOf (f (ULift.up 1)) = ℓ := addOrderOf_eq_prime hℓ1 hf
  have hval : x.down.val • f (ULift.up 1) = 0 := by
    rw [← map_nsmul, ← hx', hx]
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hord] at hval
  have hlt : x.down.val < ℓ := ZMod.val_lt x.down
  have h0 : x.down.val = 0 := Nat.eq_zero_of_dvd_of_lt hval hlt
  apply ULift.ext
  change x.down = 0
  rw [← ZMod.val_eq_zero, h0]

variable (E M : Type) [Field E] [Field M] [Algebra E M] [FiniteDimensional E M] [IsGalois E M]

variable {A : Ab.{1}}

end WeilConjectures.TraceFormula.Finiteness
end

end
