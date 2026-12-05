-- Prove2me | Definitions.hex_45.hex_89.Def_WeilConjectures_Etale_TorsionClassKillingHeavy1
-- name    : WeilConjectures_Etale_TorsionClassKillingHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:38:06.432157+00:00
-- url     : https://prove2.me/theorems/4589fed7-6a85-5c4c-89e2-5742fcdacc58
-- title:
--   Units into pushforwards along a jointly surjective family are monomorphisms
-- statement:
--   Let $(\rho_l:Y_l\to Y)_{l<r}$ be a finite family of morphisms such that every geometric point of $Y$ with algebraically closed residue field lifts to some $Y_l$. For every abelian sheaf $G$ on $Y_{ét}$, the morphism $G\to\bigoplus_l\rho_{l*}\rho_l^{*}G$ given by the units of adjunction is a monomorphism (`mono_lift_units_of_lift`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stalks detect monomorphisms; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_a7.hex_83.Thm_WeilConjectures_Etale_B7_mono_of_fibers
import Definitions.hex_55.hex_46.Def_WeilConjectures_Etale_TorsionClassKilling

attribute [local instance] WeilConjectures.Etale.B7.hasFiniteBiproducts_smallEtaleAbelianSheaf

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Units into pushforwards along a jointly surjective family are monomorphisms -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale TensorProduct

namespace WeilConjectures.Etale.B7

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

open TorsionKilling

variable {A : Type u} [CommRing A] (I : Ideal A)

section Fibers

variable {Y : Scheme.{u}}

theorem mono_lift_units_of_lift {r : ℕ} {Yl : Fin r → Scheme.{u}} (ρ : ∀ l, Yl l ⟶ Y)
    (hρ : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Y),
      ∃ l, ∃ t : Spec (.of Ω) ⟶ Yl l, t ≫ ρ l = s)
    (G : SmallEtaleAbelianSheaf Y) :
    Mono (biproduct.lift fun l ↦ (smallEtalePullbackPushforwardAdjunction (ρ l)).unit.app G) := by
  refine WeilConjectures.Etale.B7.mono_of_fibers _ fun Ω _ _ s ↦ ?_
  obtain ⟨l, t, rfl⟩ := hρ Ω s
  have hm := Embed.mono_map_unit (smallEtalePullbackPushforwardAdjunction (ρ l))
    (sheafFiberPullbackIso (ρ l) t).symm G
  have hfac : (Scheme.pointSmallEtale (t ≫ ρ l)).sheafFiber (A := Ab.{u + 1}).map
      (biproduct.lift fun l ↦ (smallEtalePullbackPushforwardAdjunction (ρ l)).unit.app G) ≫
      (Scheme.pointSmallEtale (t ≫ ρ l)).sheafFiber (A := Ab.{u + 1}).map (biproduct.π _ l) =
      (Scheme.pointSmallEtale (t ≫ ρ l)).sheafFiber (A := Ab.{u + 1}).map
        ((smallEtalePullbackPushforwardAdjunction (ρ l)).unit.app G) := by
    rw [← Functor.map_comp, biproduct.lift_π]
  rw [← hfac] at hm
  exact mono_of_mono _ ((Scheme.pointSmallEtale (t ≫ ρ l)).sheafFiber (A := Ab.{u + 1}).map
    (biproduct.π _ l))

end Fibers

end WeilConjectures.Etale.B7


