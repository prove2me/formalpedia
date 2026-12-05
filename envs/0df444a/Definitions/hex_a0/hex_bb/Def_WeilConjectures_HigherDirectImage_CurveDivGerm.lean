-- Prove2me | Definitions.hex_a0.hex_bb.Def_WeilConjectures_HigherDirectImage_CurveDivGerm
-- name    : WeilConjectures_HigherDirectImage_CurveDivGerm
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:50:14.701974+00:00
-- url     : https://prove2.me/theorems/a0bb7994-de5d-5e72-b53e-7c65999adef1
-- title:
--   Germs of a section and orders at places
-- statement:
--   For an open $V$ of an integral scheme $X$ and $t\in\Gamma(V,\mathcal O)$, the file introduces `germAt V t y` (the germ at $y\in V$) and `funcOf V t` (its image in $K(X)$; all germs have the same image). For a curve over an algebraically closed field and a $k$-point $y$ with place $v$, `stalkToPlace`: $\mathcal O_{X,y}\to\mathcal O_v$ is surjective, units of the stalk have order $0$ and a uniformizer has order $1$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b9.hex_ea.Def_WeilConjectures_Etale_CurvePic
import Definitions.hex_dd.hex_12.Def_WeilConjectures_Etale_MayerVietorisEtaleComplement
import Definitions.hex_bf.hex_58.Def_WeilConjectures_HigherDirectImage_CurveMVClass

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Germs of a section and orders at places -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}}

lemma mem_image_top (V : X.Opens) {y : X} (hy : y ∈ V) : y ∈ V.ι ''ᵁ ⊤ :=
  ⟨⟨y, hy⟩, trivial, rfl⟩

/-- The germ of a section of `V` at a point of `V`. -/
abbrev germAt (V : X.Opens) (t : Γ(V.toScheme, ⊤)) (y : X) (hy : y ∈ V) : X.presheaf.stalk y :=
  X.presheaf.germ (V.ι ''ᵁ ⊤) y (mem_image_top V hy) t

variable [IsIntegral X]

/-- The image of a section of `V` in the function field. -/
abbrev funcOf (V : X.Opens) (t : Γ(V.toScheme, ⊤)) (hη : genericPoint X ∈ V) : X.functionField :=
  germAt V t (genericPoint X) hη

lemma algebraMap_germAt (V : X.Opens) (t : Γ(V.toScheme, ⊤)) (hη : genericPoint X ∈ V) {y : X}
    (hy : y ∈ V) : algebraMap (X.presheaf.stalk y) X.functionField (germAt V t y hy) =
      funcOf V t hη := by
  have : Nonempty (V.ι ''ᵁ ⊤) := ⟨⟨y, mem_image_top V hy⟩⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField]

omit [IsIntegral X] in

lemma isPullback_mvInter_divGerm (U V : X.Opens) :
    IsPullback (mvInterToU U V) (mvInterToV U V) U.ι V.ι :=
  (etaleInter_isPullback (opensEt U) (opensEt V)).map (Scheme.Etale.forget X ⋙ Over.forget X)

variable {k : Type} [Field k] [IsAlgClosed k] (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]

/-- The map from the local ring at a `k`-point to the valuation ring of its place. -/
def stalkToPlace (y : (etalePt (kPts c)).obj (termObj X)) :
    letI := ffAlg c
    X.presheaf.stalk (y.1 (default : Spec (.of k))) →+* (placeOf c y).toValuationSubring :=
  letI := ffAlg c
  (algebraMap _ X.functionField).codRestrict (placeOf c y).toValuationSubring fun a ↦ by
    change _ ∈ (placeOf c y).toValuationSubring.toSubring
    rw [← placeOf_spec]
    exact ⟨a, rfl⟩

lemma stalkToPlace_surjective (y : (etalePt (kPts c)).obj (termObj X)) :
    Function.Surjective (stalkToPlace c y) := by
  let := ffAlg c
  intro b
  have hb : (b : X.functionField) ∈
      (algebraMap (X.presheaf.stalk (y.1 (default : Spec (.of k)))) X.functionField).range := by
    rw [placeOf_spec]
    exact b.2
  obtain ⟨a, ha⟩ := hb
  exact ⟨a, Subtype.ext ha⟩

lemma ord_placeOf_of_isUnit (y : (etalePt (kPts c)).obj (termObj X))
    {a : X.presheaf.stalk (y.1 (default : Spec (.of k)))} (ha : IsUnit a) :
    letI := ffAlg c
    (placeOf c y).ord (algebraMap _ X.functionField a) = 0 :=
  letI := ffAlg c
  (placeOf c y).ord_coe_unit (ha.map (stalkToPlace c y)).unit

lemma ord_placeOf_of_span (y : (etalePt (kPts c)).obj (termObj X))
    {a : X.presheaf.stalk (y.1 (default : Spec (.of k)))}
    (ha : Ideal.span {a} = IsLocalRing.maximalIdeal _) :
    letI := ffAlg c
    (placeOf c y).ord (algebraMap _ X.functionField a) = 1 ∧
      algebraMap _ X.functionField a ≠ 0 := by
  let := ffAlg c
  have hmax : IsLocalRing.maximalIdeal (placeOf c y).toValuationSubring =
      Ideal.span {stalkToPlace c y a} := by
    rw [← IsLocalRing.map_maximalIdeal_of_surjective _ (stalkToPlace_surjective c y), ← ha,
      Ideal.map_span, Set.image_singleton]
  have hirr := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).2 hmax
  have h1 : ((stalkToPlace c y a : (placeOf c y).toValuationSubring) : X.functionField) =
      algebraMap _ X.functionField a := rfl
  refine ⟨h1 ▸ (placeOf c y).ord_coe_irreducible hirr, fun h ↦ hirr.ne_zero ?_⟩
  rw [← h1] at h
  exact_mod_cast h

end WeilConjectures.HigherDirectImage.Curve


