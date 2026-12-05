-- Prove2me | solution 1 for WeilConjectures.Etale.pullback_genHomOf
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T15:57:19.820459+00:00
-- url     : https://prove2.me/submissions/e13204d7-1a1a-448d-b921-661750da36d1

import Mathlib
import Definitions.hex_e1.hex_93.Def_WeilConjectures_PoincareDuality_RelDualityLocal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.pullback_genHomOf`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.Etale.TorsionColim WeilConjectures.PoincareDuality

namespace WeilConjectures.Etale.RSLs5g

open WeilConjectures.PoincareDuality

set_option backward.isDefEq.respectTransparency.types false

variable {X X' : Scheme.{0}} (u : X' ⟶ X) (N : ℕ)

private lemma pb_additive : (smallEtalePullback u).Additive :=
  rightExactFunctor_le_additiveFunctor _ _ _ (by
    simp only [rightExactFunctor_iff]
    infer_instance)

private lemma pb_nsmul_id (Z : SmallEtaleAbelianSheaf X) :
    (smallEtalePullback u).map (N • 𝟙 Z) = N • 𝟙 _ := by
  have := pb_additive u
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]

private def pbIsColimit (A : X.Etale) :=
  isColimitCoforkMapOfIsColimit' (smallEtalePullback u) _ (freeToGenIsColimit N A)

private lemma cond_hom (A : X.Etale) :
    (smallEtalePullback u).map (N • 𝟙 (freeSheaf (smallEtaleSiteTopology X) A)) ≫
      (pullbackFreeIso u A).hom ≫ freeToGen N ((smallEtaleBaseChange u).obj A) = 0 := by
  rw [pb_nsmul_id, Preadditive.nsmul_comp, Category.id_comp, ← Preadditive.comp_nsmul,
    ← Category.id_comp (freeToGen N _), ← Preadditive.nsmul_comp, nsmul_comp_freeToGen,
    Limits.comp_zero]

private lemma cond_inv (A : X.Etale) :
    (N • 𝟙 (freeSheaf (smallEtaleSiteTopology X') ((smallEtaleBaseChange u).obj A))) ≫
      (pullbackFreeIso u A).inv ≫ (smallEtalePullback u).map (freeToGen N A) = 0 := by
  rw [Preadditive.nsmul_comp, Category.id_comp, ← Preadditive.comp_nsmul,
    ← Category.id_comp ((smallEtalePullback u).map (freeToGen N A)), ← Preadditive.nsmul_comp,
    ← pb_nsmul_id, ← Functor.map_comp, nsmul_comp_freeToGen, Functor.map_zero, Limits.comp_zero]

private def eHom (A : X.Etale) :
    (smallEtalePullback u).obj (genSheaf A N) ⟶ genSheaf ((smallEtaleBaseChange u).obj A) N :=
  Cofork.IsColimit.desc (pbIsColimit u N A)
    ((pullbackFreeIso u A).hom ≫ freeToGen N ((smallEtaleBaseChange u).obj A))
    (by rw [Limits.zero_comp]; exact cond_hom u N A)

private def eInv (A : X.Etale) :
    genSheaf ((smallEtaleBaseChange u).obj A) N ⟶ (smallEtalePullback u).obj (genSheaf A N) :=
  Cofork.IsColimit.desc (freeToGenIsColimit N ((smallEtaleBaseChange u).obj A))
    ((pullbackFreeIso u A).inv ≫ (smallEtalePullback u).map (freeToGen N A))
    (by rw [Limits.zero_comp]; exact cond_inv u N A)

private lemma eHom_fac (A : X.Etale) :
    (smallEtalePullback u).map (freeToGen N A) ≫ eHom u N A =
      (pullbackFreeIso u A).hom ≫ freeToGen N ((smallEtaleBaseChange u).obj A) :=
  Cofork.IsColimit.π_desc (pbIsColimit u N A)

private lemma eInv_fac (A : X.Etale) :
    freeToGen N ((smallEtaleBaseChange u).obj A) ≫ eInv u N A =
      (pullbackFreeIso u A).inv ≫ (smallEtalePullback u).map (freeToGen N A) :=
  Cofork.IsColimit.π_desc (freeToGenIsColimit N ((smallEtaleBaseChange u).obj A))

private lemma epi_pb (A : X.Etale) : Epi ((smallEtalePullback u).map (freeToGen N A)) := by
  have := epi_freeToGen N A
  infer_instance

private def eIso (A : X.Etale) :
    (smallEtalePullback u).obj (genSheaf A N) ≅ genSheaf ((smallEtaleBaseChange u).obj A) N where
  hom := eHom u N A
  inv := eInv u N A
  hom_inv_id := by
    have := epi_pb u N A
    rw [← cancel_epi ((smallEtalePullback u).map (freeToGen N A)), reassoc_of% (eHom_fac u N A),
      eInv_fac, Iso.hom_inv_id_assoc, Category.comp_id]
  inv_hom_id := by
    have := epi_freeToGen N ((smallEtaleBaseChange u).obj A)
    rw [← cancel_epi (freeToGen N ((smallEtaleBaseChange u).obj A)), reassoc_of% (eInv_fac u N A),
      eHom_fac, Iso.inv_hom_id_assoc, Category.comp_id]

private lemma eIso_naturality {A B : X.Etale} (m : A ⟶ B) :
    (smallEtalePullback u).map (genHomOf N m) ≫ (eIso u N B).hom =
      (eIso u N A).hom ≫ genHomOf N ((smallEtaleBaseChange u).map m) := by
  have := epi_pb u N A
  rw [← cancel_epi ((smallEtalePullback u).map (freeToGen N A)), ← Functor.map_comp_assoc,
    ← freeToGen_naturality, Functor.map_comp_assoc]
  change _ ≫ (smallEtalePullback u).map (freeToGen N B) ≫ eHom u N B =
    (smallEtalePullback u).map (freeToGen N A) ≫ eHom u N A ≫ _
  rw [eHom_fac, reassoc_of% (eHom_fac u N A), ← freeToGen_naturality]
  have hn := leftAdjFreeIso_hom_naturality (smallEtaleSiteTopology X') (smallEtaleSiteTopology X)
    (smallEtaleBaseChange u) (smallEtalePullbackPushforwardAdjunction u) m
  erw [reassoc_of% hn]

end WeilConjectures.Etale.RSLs5g

namespace WeilConjectures.Etale

open RSLs5g

/-- Pullback of the generator sheaves of étale schemes -/
theorem _root_.solution {X X' : Scheme.{0}} (u : X' ⟶ X) (N : ℕ) {A B : X.Etale} (m : A ⟶ B) :
    ∃ (eA : (smallEtalePullback u).obj (genSheaf A N) ≅
        genSheaf ((smallEtaleBaseChange u).obj A) N)
      (eB : (smallEtalePullback u).obj (genSheaf B N) ≅
        genSheaf ((smallEtaleBaseChange u).obj B) N),
      (smallEtalePullback u).map (genHomOf N m) ≫ eB.hom =
        eA.hom ≫ genHomOf N ((smallEtaleBaseChange u).map m) :=
  ⟨eIso u N A, eIso u N B, eIso_naturality u N m⟩

end WeilConjectures.Etale
end

end
