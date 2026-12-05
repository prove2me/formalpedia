-- Prove2me | solution 1 for WeilConjectures.Etale.B7.exists_covering_ext_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:09:30.935818+00:00
-- url     : https://prove2.me/submissions/65bdb29a-f0de-4a06-ba9e-97f057848817

import Mathlib
import Definitions.hex_20.hex_ba.Def_WeilConjectures_Etale_TorsorBasicHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.B7.exists_covering_ext_eq_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry

namespace WeilConjectures.Etale.B7

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

section Site

variable {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
  [HasSheafify J Ab.{u + 1}] [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]
  [EnoughInjectives (Sheaf J Ab.{u + 1})]

/-- Cohomology classes of positive degree vanish locally -/
theorem _root_.solution (q : ℕ) :
    ∀ (M : Sheaf J Ab.{u + 1}) {T : C} (ξ : Ext (freeSheaf J T) M (q + 1)),
      ∃ R ∈ J T, ∀ {U : C} (a : U ⟶ T), R a →
        (Ext.mk₀ ((freeSheafFunctor J).map a)).comp ξ (zero_add _) = 0 := by
  induction q with
  | zero => exact fun M T ξ ↦ Torsor.exists_covering_restrict_eq_zero J M ξ
  | succ q ih =>
    intro M T ξ
    let S := Torsor.torsorSeq J M
    have hS : S.ShortExact := Torsor.torsorSeq_shortExact J M
    have h0 : ξ.comp (Ext.mk₀ S.f) (add_zero _) = 0 := Ext.eq_zero_of_injective _
    obtain ⟨η, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS ξ h0 rfl
    obtain ⟨R, hR, hRη⟩ := ih S.X₃ η
    refine ⟨R, hR, fun a ha ↦ ?_⟩
    rw [← Ext.comp_assoc _ _ _ (zero_add _) rfl (by omega), hRη a ha, Ext.zero_comp]

end Site

section Zariski

variable {S : Type u} [CommRing S]

end Zariski

end WeilConjectures.Etale.B7
end

end
