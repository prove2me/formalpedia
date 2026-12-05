-- Prove2me | Definitions.hex_bf.hex_cb.Def_WeilConjectures_Etale_PreimmersionPointLiftHeavy
-- name    : WeilConjectures_Etale_PreimmersionPointLiftHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:08:09.613157+00:00
-- url     : https://prove2.me/theorems/bfcb25be-b707-5470-9567-20fe8698aa50
-- title:
--   Geometric points lift along preimmersions
-- statement:
--   Let $t:T\to X$ be a preimmersion, $s:\operatorname{Spec}\Omega\to X$ a point with values in a field, and $x'\in T$ with $t(x')$ the image of $s$. Then $s$ lifts to $l:\operatorname{Spec}\Omega\to T$ with $t\circ l=s$ and $l$ hitting $x'$ (`exists_lift_of_isPreimmersion`).
--
--   This is a heavy companion: it holds this lifting statement, which the module's light part leaves aside.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_fb.hex_c9.Def_WeilConjectures_Etale_LocallyConstantStalk
import Theorems.hex_a9.hex_5c.Thm_WeilConjectures_Etale_Embed_isIso_residueFieldMap_of_isPreimmersion

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Geometric points lift along preimmersions -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.Embed

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem exists_lift_of_isPreimmersion {T X : Scheme.{u}} (t : T ⟶ X) [IsPreimmersion t]
    {Ω : Type u} [Field Ω] (s : Spec (.of Ω) ⟶ X) (x' : T) (hx : t x' = s default) :
    ∃ l : Spec (.of Ω) ⟶ T, l ≫ t = s ∧ l default = x' := by
  obtain ⟨⟨y, a⟩, rfl⟩ := (Scheme.SpecToEquivOfField Ω X).symm.surjective s
  obtain rfl : t x' = y := by simp [hx, Scheme.SpecToEquivOfField]
  have := isIso_residueFieldMap_of_isPreimmersion t x'
  refine ⟨Spec.map (inv (t.residueFieldMap x') ≫ a) ≫ T.fromSpecResidueField x', ?_, ?_⟩
  · rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      ← Category.assoc, ← Spec.map_comp, IsIso.hom_inv_id_assoc]
    rfl
  · dsimp
    apply Scheme.fromSpecResidueField_apply

end WeilConjectures.Etale.Embed


