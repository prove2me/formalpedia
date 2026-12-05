-- Prove2me | solution 1 for WeilConjectures.Etale.B7.killsH_biproduct
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:26:10.962395+00:00
-- url     : https://prove2.me/submissions/7c62e849-288f-4d35-8e26-634f5a673515

import Mathlib
import Definitions.hex_55.hex_46.Def_WeilConjectures_Etale_TorsionClassKilling

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.B7.killsH_biproduct`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

attribute [local instance] WeilConjectures.Etale.B7.hasFiniteBiproducts_smallEtaleAbelianSheaf

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale TensorProduct

namespace WeilConjectures.Etale.B7

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

variable {A : Type u} [CommRing A] (I : Ideal A)

/-- The killing property is stable under finite direct sums -/
theorem _root_.solution {n r : ℕ} (f : Fin r → SmallEtaleAbelianSheaf (Spec (CommRingCat.of A)))
    (hf : ∀ l, KillsH I n (f l)) : KillsH I n (⨁ f) := by
  classical
  intro ξ
  let i := HenselPair.specMk I
  have hl := fun l ↦ hf l (ξ.comp (Ext.mk₀ ((smallEtalePullback i).map (biproduct.π f l)))
    (add_zero n))
  choose G' m N hm hN hNG hk using hl
  refine ⟨⨁ G', biproduct.map m, ∏ l, N l, ?_, Finset.prod_pos fun l _ ↦ hN l, ?_, ?_⟩
  · refine ⟨fun {Q} a b hab ↦ biproduct.hom_ext _ _ fun l ↦ ?_⟩
    have h := congrArg (· ≫ biproduct.π G' l) hab
    simp only [Category.assoc, biproduct.map_π] at h
    rw [← Category.assoc, ← Category.assoc] at h
    exact (cancel_mono (m l)).1 h
  · refine biproduct.hom_ext _ _ fun l ↦ ?_
    obtain ⟨k, hk'⟩ : N l ∣ ∏ l, N l := Finset.dvd_prod_of_mem _ (Finset.mem_univ l)
    have h0 : N l • biproduct.π G' l = 0 := by
      rw [← Category.comp_id (biproduct.π G' l), ← Preadditive.comp_nsmul, hNG l, comp_zero]
    rw [Preadditive.nsmul_comp, Category.id_comp, zero_comp, hk', mul_comm, ← smul_smul, h0,
      smul_zero]
  · let Φ : ((smallEtalePullback i).obj (⨁ f) ⟶ (smallEtalePullback i).obj (⨁ G')) →+
        Ext (freeSheaf (smallEtaleSiteTopology (Spec (CommRingCat.of (A ⧸ I))))
          (topEtale (Spec (CommRingCat.of (A ⧸ I))))) ((smallEtalePullback i).obj (⨁ G')) n :=
      { toFun g := ξ.comp (Ext.mk₀ g) (add_zero n)
        map_zero' := by rw [Ext.mk₀_zero, Ext.comp_zero]
        map_add' g₁ g₂ := by rw [Ext.mk₀_add, Ext.comp_add] }
    change Φ ((smallEtalePullback i).map (biproduct.map m)) = 0
    rw [biproduct.map_eq, Functor.map_sum, map_sum]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    change ξ.comp (Ext.mk₀ ((smallEtalePullback i).map
      (biproduct.π f l ≫ m l ≫ biproduct.ι G' l))) (add_zero n) = 0
    rw [Functor.map_comp, Functor.map_comp, ← Ext.mk₀_comp_mk₀, ← Ext.mk₀_comp_mk₀,
      ← Ext.comp_assoc_of_third_deg_zero, ← Ext.comp_assoc_of_third_deg_zero, hk l,
      Ext.zero_comp]

end WeilConjectures.Etale.B7
end

end
