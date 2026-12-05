-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.exists_factor_qlzl
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:06:35.721805+00:00
-- url     : https://prove2.me/submissions/e99c3e17-de14-4d82-95bd-d2c7fefb646e

import Mathlib
import Definitions.hex_b6.hex_63.Def_WeilConjectures_PoincareDuality_CurveTracePairingComplement
import Definitions.hex_a4.hex_df.Def_WeilConjectures_PoincareDuality_TraceFKQDivisible
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.exists_factor_qlzl`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

lemma exists_extend_qlzl {A B : Type*} [AddCommGroup A] [AddCommGroup B] (ι : A →+ B)
    (hι : Function.Injective ι) (φ : A →+ QlZl ℓ) : ∃ ψ : B →+ QlZl ℓ, ψ.comp ι = φ :=
  (Module.Baer.of_divisible (QlZl ℓ)).extension_property_addMonoidHom ι hι φ

/-- Homomorphisms to Q_ℓ/Z_ℓ extend -/
theorem _root_.solution {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (φ : A →+ QlZl ℓ) (hφ : ∀ a, f a = 0 → φ a = 0) : ∃ ψ : B →+ QlZl ℓ, ∀ a, ψ (f a) = φ a := by
  have hker : f.ker ≤ φ.ker := fun a ha => by simpa using hφ a (by simpa using ha)
  obtain ⟨ψ, hψ⟩ := exists_extend_qlzl ℓ f.range.subtype Subtype.val_injective
    ((QuotientAddGroup.lift f.ker φ hker).comp
      (QuotientAddGroup.quotientKerEquivRange f).symm.toAddMonoidHom)
  refine ⟨ψ, fun a => ?_⟩
  have h1 : ψ (f a) = ((QuotientAddGroup.lift f.ker φ hker).comp
      (QuotientAddGroup.quotientKerEquivRange f).symm.toAddMonoidHom) ⟨f a, a, rfl⟩ := by
    rw [← hψ]
    rfl
  have h2 : (QuotientAddGroup.quotientKerEquivRange f).symm ⟨f a, a, rfl⟩ = (a : A ⧸ f.ker) := by
    rw [AddEquiv.symm_apply_eq]
    rfl
  rw [h1]
  show QuotientAddGroup.lift f.ker φ hker
    ((QuotientAddGroup.quotientKerEquivRange f).symm ⟨f a, a, rfl⟩) = φ a
  rw [h2]
  rfl

section Dual

variable {Xb Zc : Scheme.{0}}
  (i : Zc ⟶ Xb)
  [IsClosedImmersion i]

end Dual

end WeilConjectures.PoincareDuality
end

end
