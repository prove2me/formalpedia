-- Prove2me | Definitions.hex_e1.hex_93.Def_WeilConjectures_PoincareDuality_RelDualityLocal
-- name    : WeilConjectures_PoincareDuality_RelDualityLocal
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T14:17:06.819718+00:00
-- url     : https://prove2.me/theorems/e1938649-636a-5226-bee4-a0f25d92f6d8
-- title:
--   Generator sheaves as quotients of free sheaves
-- statement:
--   `freeToGen N V`: the map from the free sheaf $\mathbb Z_V$ to the generator sheaf $(\mathbb Z/N)_V$, the cokernel of multiplication by $N$ (`genSC`, `freeToGenIsColimit`), naturally in $V$ (`genSCMap`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d2.hex_09.Def_WeilConjectures_PoincareDuality_RelDualityGen

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Generator sheaves as quotients of free sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

section GenCokernel

variable {X : Scheme.{0}} (N : ℕ)

/-- The map from the free sheaf on `V` to the generator sheaf `(ℤ/N)_V`. -/
def freeToGen (V : X.Etale) : freeSheaf (smallEtaleSiteTopology X) V ⟶ genSheaf V N :=
  (homFreeSheafEquiv (smallEtaleSiteTopology X) V (genSheaf V N)).symm (eSec V N)

lemma homFree_freeToGen (V : X.Etale) :
    homFreeSheafEquiv (smallEtaleSiteTopology X) V (genSheaf V N) (freeToGen N V) = eSec V N :=
  Equiv.apply_symm_apply _ _

lemma nsmul_comp_freeToGen (V : X.Etale) :
    (N • 𝟙 (freeSheaf (smallEtaleSiteTopology X) V)) ≫ freeToGen N V = 0 := by
  rw [Preadditive.nsmul_comp, Category.id_comp, ← Category.comp_id (freeToGen N V),
    ← Preadditive.comp_nsmul, nsmul_id_genSheaf, Limits.comp_zero]

lemma nsmul_homFree_eq_zero {V : X.Etale} {G : SmallEtaleAbelianSheaf X}
    (g' : freeSheaf (smallEtaleSiteTopology X) V ⟶ G)
    (h : (N • 𝟙 (freeSheaf (smallEtaleSiteTopology X) V)) ≫ g' = 0) :
    N • homFreeSheafEquiv (smallEtaleSiteTopology X) V G g' = 0 := by
  rw [homFreeSheafEquiv_eq, ← nsmul_hom_apply, ← Category.id_comp g', ← Preadditive.nsmul_comp,
    h, zero_hom_apply]

/-- The generator sheaf is the cokernel of multiplication by `N` on the free sheaf. -/
def freeToGenIsColimit (V : X.Etale) :
    IsColimit (CokernelCofork.ofπ (freeToGen N V) (nsmul_comp_freeToGen N V)) :=
  CokernelCofork.IsColimit.ofπ (freeToGen N V) (nsmul_comp_freeToGen N V)
    (fun g' h ↦ gen (homFreeSheafEquiv (smallEtaleSiteTopology X) V _ g')
      (nsmul_homFree_eq_zero N g' h))
    (fun g' h ↦ by
      apply (homFreeSheafEquiv (smallEtaleSiteTopology X) V _).injective
      rw [homFreeSheafEquiv_comp, homFree_freeToGen, gen_app_eSec])
    (fun g' h m hm ↦ by
      apply hom_ext_eSec
      rw [gen_app_eSec, ← hm, homFreeSheafEquiv_comp, homFree_freeToGen])

lemma epi_freeToGen (V : X.Etale) : Epi (freeToGen N V) :=
  ⟨fun {Z} u v huv ↦ hom_ext_eSec (by
    have e := congrArg (homFreeSheafEquiv (smallEtaleSiteTopology X) V Z) huv
    rwa [homFreeSheafEquiv_comp, homFreeSheafEquiv_comp, homFree_freeToGen] at e)⟩

/-- The short complex `ℤ_V ⟶ ℤ_V ⟶ (ℤ/N)_V`. -/
abbrev genSC (V : X.Etale) : ShortComplex (SmallEtaleAbelianSheaf X) :=
  ShortComplex.mk (N • 𝟙 (freeSheaf (smallEtaleSiteTopology X) V)) (freeToGen N V)
    (nsmul_comp_freeToGen N V)

lemma freeToGen_naturality {A B : X.Etale} (m : A ⟶ B) :
    (freeSheafFunctor (smallEtaleSiteTopology X)).map m ≫ freeToGen N B =
      freeToGen N A ≫ genHomOf N m := by
  apply (homFreeSheafEquiv (smallEtaleSiteTopology X) A _).injective
  rw [homFreeSheafEquiv_naturality, homFreeSheafEquiv_comp, homFree_freeToGen,
    homFree_freeToGen, genHomOf_app_eSec]

/-- The map of short complexes induced by a morphism of étale objects. -/
def genSCMap {A B : X.Etale} (m : A ⟶ B) : genSC N A ⟶ genSC N B where
  τ₁ := (freeSheafFunctor (smallEtaleSiteTopology X)).map m
  τ₂ := (freeSheafFunctor (smallEtaleSiteTopology X)).map m
  τ₃ := genHomOf N m
  comm₁₂ := by
    show (freeSheafFunctor (smallEtaleSiteTopology X)).map m ≫ (N • 𝟙 _) =
      (N • 𝟙 _) ≫ (freeSheafFunctor (smallEtaleSiteTopology X)).map m
    rw [Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.comp_id, Category.id_comp]
  comm₂₃ := freeToGen_naturality N m

end GenCokernel

end WeilConjectures.PoincareDuality


