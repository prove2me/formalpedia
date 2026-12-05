-- Prove2me | solution 1 for WeilConjectures.HigherDirectImage.Curve.not_mem_preimage_secCompl_iff
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:29:21.930279+00:00
-- url     : https://prove2.me/submissions/489f33b2-dbeb-4047-b585-59287c95ba2b

import Mathlib
import Definitions.hex_5f.hex_85.Def_WeilConjectures_HigherDirectImage_CurveSecBC

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.HigherDirectImage.Curve.not_mem_preimage_secCompl_iff`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry IsLocalRing TensorProduct

namespace WeilConjectures.HigherDirectImage.Curve

set_option backward.isDefEq.respectTransparency.types false

section BC

variable {R : Type} [CommRing R] {X : Scheme.{0}} {c : X ⟶ Spec (.of R)} {σ : Spec (.of R) ⟶ X}
  {L : Type} [Field L] {ρ : Spec (.of L) ⟶ Spec (.of R)} {Y : Scheme.{0}} {g : Y ⟶ X}
  {cY : Y ⟶ Spec (.of L)}

variable (hσ : σ ≫ c = 𝟙 _) (hP : IsPullback g cY c ρ)

/-- The preimage of the complement of a section -/
theorem _root_.solution (hZ : IsClosed (Set.range σ)) (y : Y) :
    y ∉ g ⁻¹ᵁ secCompl σ hZ ↔ y = secBCPt hσ hP := by
  change ¬ (g y ∉ Set.range σ) ↔ _
  rw [not_not]
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback y q hq.symm
    have h := isPullback_secBC hσ hP
    have hw : secBC hσ hP (h.isoPullback.inv z) = y := by
      rw [← Scheme.Hom.comp_apply, h.isoPullback_inv_fst, hz]
    rw [← hw]
    exact congrArg _ (Subsingleton.elim _ _)
  · rintro rfl
    exact ⟨ρ default, (g_secBC_apply hσ hP _).symm⟩

end BC

end WeilConjectures.HigherDirectImage.Curve
end

end
