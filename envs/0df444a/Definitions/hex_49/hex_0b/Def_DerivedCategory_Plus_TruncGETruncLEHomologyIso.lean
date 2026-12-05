-- Prove2me | Definitions.hex_49.hex_0b.Def_DerivedCategory_Plus_TruncGETruncLEHomologyIso
-- name    : DerivedCategory_Plus_TruncGETruncLEHomologyIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:09:04.420361+00:00
-- url     : https://prove2.me/theorems/490b7afd-5246-514b-b867-6b4d0a20bc5d
-- title:
--   $\tau_{\ge q}\tau_{\le q}K\cong H^q(K)[-q]$, naturally in $K$
-- statement:
--   Let $\mathcal A$ be an abelian category and $q\in\mathbb Z$. On $D^+(\mathcal A)$:
--
--   - `plus_truncLE_homologyIso q`: $H^q(\tau_{\le q}K)\cong H^q(K)$, naturally in $K$;
--   - `truncGETruncLEHomologyIso q`: the natural isomorphism $\tau_{\ge q}\tau_{\le q}K\cong H^q(K)[-q]$.
--
--   **Formalization Note.** `plus_truncLE_homologyIso` and the lemma that it is an isomorphism are `private`.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Remark 12.4 (tag 08J5), last distinguished triangle, p. 42. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_98.hex_30.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeTruncationNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $\tau_{\ge q}\tau_{\le q}K\cong H^q(K)[-q]$, naturally in $K$ -/

set_option autoImplicit false

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

private theorem plus_truncLE_homologyMap_isIso
    {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
    (q : ℤ) (K : DerivedCategory.Plus A) :
    IsIso ((DerivedCategory.Plus.homologyFunctor A q).map
      ((DerivedCategory.Plus.TStructure.t.truncLEι q).app K)) := by
  let t := DerivedCategory.Plus.TStructure.t (C := A)
  let T := DerivedCategory.Plus.ι.mapTriangle.obj ((t.triangleLEGT q).obj K)
  have hT : T ∈ distTriang (DerivedCategory A) :=
    DerivedCategory.Plus.ι.map_distinguished _ (t.triangleLEGT_distinguished q K)
  let G := (t.truncGT q).obj K
  letI lowerBound : G.IsGE (q + 1) := inferInstance
  have hprev : IsZero ((DerivedCategory.homologyFunctor A (q - 1)).obj T.obj₃) :=
    DerivedCategory.Plus.isZero_homology_of_isGE G (q + 1) (q - 1) (by omega)
  have hcurrent : IsZero ((DerivedCategory.homologyFunctor A q).obj T.obj₃) :=
    DerivedCategory.Plus.isZero_homology_of_isGE G (q + 1) q (by omega)
  letI inclusionMono : Mono ((DerivedCategory.homologyFunctor A q).map T.mor₁) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff
      T hT (q - 1) q (by omega)).mpr (hprev.eq_of_src _ _)
  letI inclusionEpi : Epi ((DerivedCategory.homologyFunctor A q).map T.mor₁) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T hT q).mpr
      (hcurrent.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi ((DerivedCategory.homologyFunctor A q).map T.mor₁)

/-- The natural isomorphism `H^q(τ_{≤ q} K) ≅ H^q(K)`. -/
private def plus_truncLE_homologyIso
    {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
    (q : ℤ) :
    DerivedCategory.Plus.TStructure.t.truncLE q ⋙
        DerivedCategory.Plus.homologyFunctor A q ≅
      DerivedCategory.Plus.homologyFunctor A q := by
  let t := DerivedCategory.Plus.TStructure.t (C := A)
  let H := DerivedCategory.Plus.homologyFunctor A q
  let eta : t.truncLE q ⋙ H ⟶ H :=
    Functor.whiskerRight (t.truncLEι q) H ≫ (Functor.leftUnitor H).hom
  letI componentIso : ∀ K, IsIso (eta.app K) := by
    intro K
    change IsIso (H.map ((t.truncLEι q).app K) ≫ 𝟙 _)
    rw [Category.comp_id]
    exact plus_truncLE_homologyMap_isIso q K
  letI naturalIso : IsIso eta := NatIso.isIso_of_isIso_app eta
  exact asIso eta

/-- The natural isomorphism `τ_{≥ q} τ_{≤ q} K ≅ H^q(K)[-q]`. -/
def DerivedCategory.Plus.truncGETruncLEHomologyIso
    {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
    (q : ℤ) :
    DerivedCategory.Plus.TStructure.t.truncLE q ⋙
        DerivedCategory.Plus.TStructure.t.truncGE q ≅
      DerivedCategory.Plus.homologyFunctor A q ⋙
        DerivedCategory.Plus.singleFunctor A q := by
  let t := DerivedCategory.Plus.TStructure.t (C := A)
  let H := DerivedCategory.Plus.homologyFunctor A q
  let S := DerivedCategory.Plus.singleFunctor A q
  letI truncatedUpperBound : ∀ K, ((t.truncLE q).obj K).IsLE q := by
    intro K
    infer_instance
  exact WeilConjectures.PoincareDuality.TraceFK.topTruncationNatIso
      (t.truncLE q) q ≪≫
    (Functor.associator (t.truncLE q) H S).symm ≪≫
    Functor.isoWhiskerRight (plus_truncLE_homologyIso (A := A) q) S


