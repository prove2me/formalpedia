-- Prove2me | solution 1 for WeilConjectures.Etale.HenselPair.surjective_unitTop_of_mono
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:21:46.384748+00:00
-- url     : https://prove2.me/submissions/00feefb1-3504-4e07-a939-24c61b3a644d

import Mathlib
import Definitions.hex_a6.hex_cc.Def_WeilConjectures_Etale_HenselianGlobalSectionsHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.HenselPair.surjective_unitTop_of_mono`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.HenselPair

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {A : Type u} [CommRing A] (I : Ideal A)

local notation "𝕏" => Spec (CommRingCat.of A)

/-- Surjectivity on global sections over a henselian pair passes to subsheaves -/
theorem _root_.solution [HenselianRing A I] {F G : SmallEtaleAbelianSheaf 𝕏}
    (φ : F ⟶ G) [Mono φ] (hG : Function.Surjective (unitTop I G)) :
    Function.Surjective (unitTop I F) := by
  intro t
  let iφ := (smallEtalePullback (specMk I)).map φ
  obtain ⟨s, hs⟩ := hG (iφ.hom.app (op (topZ I)) t)
  have hz : (smallEtalePullback (specMk I)).map φ ≫
      (smallEtalePullback (specMk I)).map (cokernel.π φ) = 0 := by
    rw [← Functor.map_comp, cokernel.condition, Functor.map_zero]
  have h0 : unitTop I (cokernel φ) ((cokernel.π φ).hom.app (op (topEtale 𝕏)) s) = 0 := by
    rw [unitTop_naturality, hs]
    have := ConcreteCategory.congr_hom (congrArg (fun ψ ↦ ψ.hom.app (op (topZ I))) hz) t
    exact this
  have hp : (cokernel.π φ).hom.app (op (topEtale 𝕏)) s = 0 :=
    injective_unitTop I (cokernel φ) (h0.trans (map_zero _).symm)
  obtain ⟨r, hr⟩ := exists_preimage_of_cokernel φ (topEtale 𝕏) s hp
  refine ⟨r, ?_⟩
  apply injective_app_of_mono iφ (topZ I)
  rw [← unitTop_naturality, hr, hs]

attribute [instance] FinitePushforwardDatum.isFinite

end WeilConjectures.Etale.HenselPair
end

end
