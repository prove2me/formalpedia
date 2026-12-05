-- Prove2me | Definitions.hex_18.hex_d9.Def_WeilConjectures_HigherDirectImage_CurveMVPullback
-- name    : WeilConjectures_HigherDirectImage_CurveMVPullback
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:21:09.746594+00:00
-- url     : https://prove2.me/theorems/18d90bef-a789-5a4b-9d81-a156a1a43fd1
-- title:
--   The Mayer–Vietoris boundary and restriction
-- statement:
--   For $a:A\to B$, covers $U,V$ of $B$ and $U',V'$ of $A$ with compatible maps, the file introduces `bcTopIsTerminal` and `mvPbMap`: the morphism from the Mayer–Vietoris sequence of $A$ to the pullback of that of $B$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 50.2 (tag 0EYK), relative Mayer–Vietoris, p. 73. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8d.hex_a6.Def_WeilConjectures_Etale_CohPullback
import Definitions.hex_81.hex_19.Def_WeilConjectures_Etale_GabberRestriction
import Definitions.hex_dd.hex_12.Def_WeilConjectures_Etale_MayerVietorisEtaleComplement
import Definitions.hex_bf.hex_58.Def_WeilConjectures_HigherDirectImage_CurveMVClass

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Mayer–Vietoris boundary and restriction -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

variable {A B : Scheme.{u}} (a : A ⟶ B) (U V : B.Etale) (U' V' : A.Etale)
  (u : U' ⟶ (smallEtaleBaseChange a).obj U) (v : V' ⟶ (smallEtaleBaseChange a).obj V)
  (w : etaleInter U' V' ⟶ (smallEtaleBaseChange a).obj (etaleInter U V))
  (hu : pullback.fst (toTermObj U') (toTermObj V') ≫ u =
    w ≫ (smallEtaleBaseChange a).map (pullback.fst (toTermObj U) (toTermObj V)))
  (hv : pullback.snd (toTermObj U') (toTermObj V') ≫ v =
    w ≫ (smallEtaleBaseChange a).map (pullback.snd (toTermObj U) (toTermObj V)))

/-- The base change of the final object is terminal. -/
def bcTopIsTerminal : IsTerminal ((smallEtaleBaseChange a).obj (topEtale B)) :=
  (termIsTerminal A).ofIso (asIso (tZ a))

@[reassoc]
lemma pfi_inv_naturality {W' W : B.Etale} (c : W' ⟶ W) :
    (pullbackFreeIso a W').inv ≫
        (smallEtalePullback a).map ((freeSheafFunctor (smallEtaleSiteTopology B)).map c) =
      (freeSheafFunctor (smallEtaleSiteTopology A)).map ((smallEtaleBaseChange a).map c) ≫
        (pullbackFreeIso a W).inv :=
  leftAdjFreeIso_inv_naturality (c := c) ..

include hu hv in
lemma mvPbMap_comm₁₂ :
    biprod.lift ((freeSheafFunctor (smallEtaleSiteTopology A)).map
        (pullback.fst (toTermObj U') (toTermObj V')))
      (-(freeSheafFunctor (smallEtaleSiteTopology A)).map
        (pullback.snd (toTermObj U') (toTermObj V'))) ≫
      biprod.desc ((freeSheafFunctor _).map u ≫ (pullbackFreeIso a U).inv ≫
          (smallEtalePullback a).map biprod.inl)
        ((freeSheafFunctor _).map v ≫ (pullbackFreeIso a V).inv ≫
          (smallEtalePullback a).map biprod.inr) =
    ((freeSheafFunctor _).map w ≫ (pullbackFreeIso a _).inv) ≫
      (smallEtalePullback a).map (biprod.lift ((freeSheafFunctor (smallEtaleSiteTopology B)).map
        (pullback.fst (toTermObj U) (toTermObj V)))
      (-(freeSheafFunctor (smallEtaleSiteTopology B)).map
        (pullback.snd (toTermObj U) (toTermObj V)))) := by
  rw [biprod.lift_desc, biprod.lift_eq, Functor.map_add, Preadditive.neg_comp,
    Preadditive.neg_comp, Functor.map_neg, Functor.map_comp, Functor.map_comp,
    Preadditive.comp_add, Preadditive.comp_neg, Category.assoc, Category.assoc, pfi_inv_naturality_assoc,
    pfi_inv_naturality_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, hu, hv,
    Functor.map_comp_assoc, Functor.map_comp_assoc]

lemma mvPbMap_comm_inl (T : B.Etale) (T' : A.Etale) (i : T ⟶ topEtale B)
    (i' : T' ⟶ topEtale A) (t : T' ⟶ (smallEtaleBaseChange a).obj T) :
    (freeSheafFunctor _).map i' ≫ tau a =
      (freeSheafFunctor _).map t ≫ (pullbackFreeIso a T).inv ≫
        (smallEtalePullback a).map ((freeSheafFunctor _).map i) := by
  rw [pfi_inv_naturality, tau, ← Category.assoc, ← Functor.map_comp, ← Category.assoc, ← Functor.map_comp]
  congr 2
  exact (bcTopIsTerminal a).hom_ext _ _

lemma mvPbMap_comm₂₃ :
    biprod.desc ((freeSheafFunctor (smallEtaleSiteTopology A)).map (toTermObj U'))
        ((freeSheafFunctor (smallEtaleSiteTopology A)).map (toTermObj V')) ≫ tau a =
      biprod.desc ((freeSheafFunctor _).map u ≫ (pullbackFreeIso a U).inv ≫
          (smallEtalePullback a).map biprod.inl)
        ((freeSheafFunctor _).map v ≫ (pullbackFreeIso a V).inv ≫
          (smallEtalePullback a).map biprod.inr) ≫
      (smallEtalePullback a).map
        (biprod.desc ((freeSheafFunctor (smallEtaleSiteTopology B)).map (toTermObj U))
          ((freeSheafFunctor (smallEtaleSiteTopology B)).map (toTermObj V))) := by
  apply biprod.hom_ext'
  · rw [biprod.inl_desc_assoc, biprod.inl_desc_assoc, Category.assoc, Category.assoc,
      ← Functor.map_comp, biprod.inl_desc]
    exact mvPbMap_comm_inl a U U' (toTermObj U) (toTermObj U') u
  · rw [biprod.inr_desc_assoc, biprod.inr_desc_assoc, Category.assoc, Category.assoc,
      ← Functor.map_comp, biprod.inr_desc]
    exact mvPbMap_comm_inl a V V' (toTermObj V) (toTermObj V') v

/-- The morphism from the Mayer–Vietoris sequence of `A` to the pullback of that of `B`. -/
def mvPbMap : etaleMVShortComplex U' V' ⟶
    (etaleMVShortComplex U V).map (smallEtalePullback a) where
  τ₁ := (freeSheafFunctor _).map w ≫ (pullbackFreeIso a _).inv
  τ₂ := biprod.desc ((freeSheafFunctor _).map u ≫ (pullbackFreeIso a U).inv ≫
      (smallEtalePullback a).map biprod.inl)
    ((freeSheafFunctor _).map v ≫ (pullbackFreeIso a V).inv ≫
      (smallEtalePullback a).map biprod.inr)
  τ₃ := tau a
  comm₁₂ := (mvPbMap_comm₁₂ a U V U' V' u v w hu hv).symm
  comm₂₃ := (mvPbMap_comm₂₃ a U V U' V' u v).symm

variable [Mono U.hom] [Mono V.hom] [Mono U'.hom] [Mono V'.hom]
  (hUV : Set.range U.hom ∪ Set.range V.hom = Set.univ)
  (hUV' : Set.range U'.hom ∪ Set.range V'.hom = Set.univ)

end WeilConjectures.HigherDirectImage.Curve


