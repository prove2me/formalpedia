-- Prove2me | Definitions.hex_67.hex_ec.Def_WeilConjectures_Etale_HenselianGlobalSectionsHeavy2
-- name    : WeilConjectures_Etale_HenselianGlobalSectionsHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T08:59:17.215085+00:00
-- url     : https://prove2.me/theorems/67ec5967-bed0-5d29-b719-8e3461578daf
-- title:
--   Global sections of finite pushforwards and of embeddable sheaves over a henselian pair
-- statement:
--   Let $(A,I)$ be a henselian pair. For $\pi:X'\to\operatorname{Spec}A$ finite and an abelian group $M$, the unit map on global sections is bijective for $\pi_*\underline M$ (`bijective_unitTop_pushforward_const`), and for every sheaf embedding into a finite sum of finite pushforwards (`bijective_unitTop_of_embeds`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 82.7 (tag 09ZI, Gabber): for a henselian pair $(A,I)$ and a torsion sheaf $F$, $H^q(\operatorname{Spec}A,F)=H^q(\operatorname{Spec}A/I,F|_Z)$, p. 151. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_36.hex_bf.Thm_WeilConjectures_Etale_HenselPair_surjective_unitTop_of_mono
import Definitions.hex_a6.hex_cc.Def_WeilConjectures_Etale_HenselianGlobalSectionsHeavy1
import Definitions.hex_e3.hex_2f.Def_WeilConjectures_Etale_HenselianLocallyConstantSectionsHeavy2

attribute [local instance] WeilConjectures.Etale.HenselPair.hasFiniteBiproducts_sheaf

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global sections of finite pushforwards and of embeddable sheaves over a henselian pair -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.HenselPair

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {A : Type u} [CommRing A] (I : Ideal A)

local notation "𝕏" => Spec (CommRingCat.of A)

theorem bijective_unitTop_pushforward_const [HenselianRing A I] {X' : Scheme.{u}}
    (π : X' ⟶ 𝕏) [IsFinite π] (M : Ab.{u + 1}) :
    Function.Bijective (unitTop I ((smallEtalePushforward π).obj (const X' M))) :=
  ⟨injective_unitTop I _, WeilConjectures.Etale.HenselPair.surjective_unitTop_of_mono I
    ((smallEtalePushforward π).map (LocConstU.phiLC M))
    (bijective_unitTop_pushforward_LC I M π).2⟩

attribute [instance] FinitePushforwardDatum.isFinite

theorem bijective_unitTop_of_embeds [HenselianRing A I] {F : SmallEtaleAbelianSheaf 𝕏}
    (hF : EmbedsInFinitePushforwards F) : Function.Bijective (unitTop I F) := by
  obtain ⟨n, d, φ, hφ⟩ := hF
  refine ⟨injective_unitTop I F, WeilConjectures.Etale.HenselPair.surjective_unitTop_of_mono I φ ?_⟩
  exact surjective_unitTop_biproduct I _ fun l ↦
    (bijective_unitTop_pushforward_const I (d l).f (d l).M).2

end WeilConjectures.Etale.HenselPair


