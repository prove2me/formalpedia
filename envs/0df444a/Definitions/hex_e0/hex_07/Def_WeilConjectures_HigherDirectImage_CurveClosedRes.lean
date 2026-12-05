-- Prove2me | Definitions.hex_e0.hex_07.Def_WeilConjectures_HigherDirectImage_CurveClosedRes
-- name    : WeilConjectures_HigherDirectImage_CurveClosedRes
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:09:05.608742+00:00
-- url     : https://prove2.me/theorems/e0076b61-765e-507f-b00e-0c5f950e4577
-- title:
--   Bijectivity from a prime cardinality
-- statement:
--   A homomorphism between finite groups of the same prime order which is nonzero on some element is bijective.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_75.hex_8e.Def_WeilConjectures_HigherDirectImage_CurveFibrePic
import Definitions.hex_e4.hex_3e.Def_WeilConjectures_HigherDirectImage_CurveSpSquare

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Bijectivity from a prime cardinality -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib WeilConjectures.HigherDirectImage.Res WeilConjectures.HigherDirectImage.Closed WeilConjectures.Etale.GabberAffine

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ Spec (.of A)} {t : Spec (.of Ω') ⟶ Spec (.of A)}
  (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)
  (K : Type) [Field K] [PerfectField K] [Algebra K A] [Algebra.FiniteType K A]

theorem bijective_of_natCard_prime {G H : Type*} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hG : Nat.card G = ℓ) (hH : Nat.card H = ℓ) {y : G} (hy : f y ≠ 0) :
    Function.Bijective f := by
  have : Fact (Nat.card G).Prime := ⟨hG ▸ hℓ⟩
  have : Finite H := Nat.finite_of_card_ne_zero (hH ▸ hℓ.ne_zero)
  have hinj : Function.Injective f := by
    rcases f.ker.eq_bot_or_eq_top_of_prime_card with h | h
    · exact (AddMonoidHom.ker_eq_bot_iff f).1 h
    · exact absurd ((AddMonoidHom.mem_ker).1 (h ▸ AddSubgroup.mem_top y)) hy
  exact hinj.bijective_of_nat_card_le (by rw [hG, hH])

end WeilConjectures.HigherDirectImage.Curve


