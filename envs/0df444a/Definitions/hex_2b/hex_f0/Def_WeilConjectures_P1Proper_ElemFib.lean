-- Prove2me | Definitions.hex_2b.hex_f0.Def_WeilConjectures_P1Proper_ElemFib
-- name    : WeilConjectures_P1Proper_ElemFib
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:33:13.143099+00:00
-- url     : https://prove2.me/theorems/2bf0fe09-3df0-507c-b01d-93a88c2ce105
-- title:
--   Elementary fibrations and their strictly local base change
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. The file introduces these objects (`ElemFibData`, `XO`, `pO`, `πO`, `mSh`, `X0`, `i0`, `π0`), proves that the squares defining $X_O$ and $X_0$ are cartesian, identifies $X_O$ with the scheme used to compute stalks of higher direct images (`yshIsoXO`, `yshEquivXO`), and transports $\operatorname{Ext}$ groups along isomorphisms of sheaves and of schemes (`extIsoEquiv`, `extResIsoEquiv`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 53.1 (tag 03Q9), p. 81. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.10 (tag 0A4F) and its proof, p. 185–186. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_10.hex_a0.Def_WeilConjectures_ArtinApprox_SepReduction
import Definitions.hex_d0.hex_23.Def_WeilConjectures_Etale_IdempotentLiftingP1
import Definitions.hex_70.hex_56.Def_WeilConjectures_Etale_IntegralLimit
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_95.hex_57.Def_WeilConjectures_P1Proper_AssemblyVanish
import Definitions.hex_34.hex_b7.Def_WeilConjectures_P1Proper_ElemFibTorsion
import Definitions.hex_e9.hex_b7.Def_WeilConjectures_P1Proper_StrictDescentProper
import Definitions.hex_1d.hex_42.Def_WeilConjectures_P1Proper_TorsorClass

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Elementary fibrations and their strictly local base change -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.P1Proper.ElemFib

open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.Etale.ProperBaseChangeP1 WeilConjectures.P1Proper.Torsor0A5G

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

/-- An elementary fibration: a scheme over `Spec A` with a finite morphism to `ℙ¹_A` over `Spec A`. -/
structure ElemFibData (A : Type) [CommRing A] where

  X : Scheme.{0}

  f : X ⟶ Spec (.of A)

  π : X ⟶ P1 A

  isFinite_π : IsFinite π := by infer_instance

  fac : π ≫ P1.π A = f

attribute [instance] ElemFibData.isFinite_π

namespace ElemFibData

variable {A : Type} [CommRing A] (D : ElemFibData A)

/-- The structure morphism of an elementary fibration is quasi-compact. Registered as an instance. -/
instance quasiCompact_f : QuasiCompact D.f := D.fac ▸ inferInstance

/-- The structure morphism of an elementary fibration is quasi-separated. Registered as an instance. -/
instance quasiSeparated_f : QuasiSeparated D.f := D.fac ▸ inferInstance

end ElemFibData

section Transport

variable {X : Scheme.{0}}

/-- `Ext` from the free sheaf on the final object, transported along an isomorphism of sheaves. -/
def extIsoEquiv {G G' : SmallEtaleAbelianSheaf X} (e : G ≅ G') (n : ℕ) :
    Ext (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) G n ≃+
      Ext (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) G' n :=
  AddEquiv.ofBijective (CohColim.push e.hom) (CohPb.ext_postcomp_bijective e n)

/-- `Ext` from the free sheaf on the final object, transported along an isomorphism of schemes. -/
def extResIsoEquiv {X Y : Scheme.{0}} (e : X ⟶ Y) [IsIso e] (G : SmallEtaleAbelianSheaf Y)
    (n : ℕ) :
    Ext (freeSheaf (smallEtaleSiteTopology Y) (topEtale Y)) G n ≃+
      Ext (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) ((smallEtalePullback e).obj G) n :=
  AddEquiv.ofBijective (GabberAffine.res e G n) (P1BaseChange.bijective_res_of_isIso e G n)

end Transport

section Fibres

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))

/-- The base change `X ×_A O^sh`. -/
abbrev XO : Scheme.{0} := pullback D.π (P1.bcMap A (OSh s))

/-- The projection `X ×_A O^sh → X`. -/
abbrev pO : XO D s ⟶ D.X := pullback.fst D.π (P1.bcMap A (OSh s))

/-- The finite morphism `X ×_A O^sh → ℙ¹_{O^sh}`. -/
abbrev πO : XO D s ⟶ P1 (OSh s) := pullback.snd D.π (P1.bcMap A (OSh s))

theorem isPullback_πO : IsPullback (pO D s) (πO D s) D.π (P1.bcMap A (OSh s)) :=
  IsPullback.of_hasPullback _ _

theorem isPullback_XO :
    IsPullback (pO D s) (πO D s ≫ P1.π (OSh s)) D.f (ShStalk.tc s) := by
  have h := (isPullback_πO D s).paste_vert (P1BaseChange.isPullback_tc s)
  rw [D.fac] at h
  exact h

/-- The identification of `X ×_A O^sh` with the scheme computing stalks. -/
def yshIsoXO : XO D s ≅ ShStalk.Ysh s D.f := (isPullback_XO D s).isoPullback

lemma yshIsoXO_hom_psh : (yshIsoXO D s).hom ≫ ShStalk.psh s D.f = pO D s :=
  (isPullback_XO D s).isoPullback_hom_fst

/-- The maximal ideal of `O^sh`. -/
abbrev mSh : Ideal (OSh s) := IsLocalRing.maximalIdeal (OSh s)

/-- The closed fibre `X_O ×_{ℙ¹_{O^sh}} ℙ¹_κ`. -/
abbrev X0 : Scheme.{0} := pullback (πO D s) (iP1 (mSh s))

/-- The closed immersion of the closed fibre into `X ×_A O^sh`. -/
abbrev i0 : X0 D s ⟶ XO D s := pullback.fst (πO D s) (iP1 (mSh s))

/-- The finite morphism from the closed fibre to `ℙ¹_κ`. -/
abbrev π0 : X0 D s ⟶ P1 (OSh s ⧸ mSh s) := pullback.snd (πO D s) (iP1 (mSh s))

theorem isPullback_π0 : IsPullback (i0 D s) (π0 D s) (πO D s) (iP1 (mSh s)) :=
  IsPullback.of_hasPullback _ _

theorem isPullback_X0 :
    IsPullback (i0 D s) (π0 D s ≫ P1.π (OSh s ⧸ mSh s)) (πO D s ≫ P1.π (OSh s))
      (Spec.map (CommRingCat.ofHom (algebraMap (OSh s) (OSh s ⧸ mSh s)))) :=
  (isPullback_π0 D s).paste_vert (P1.isPullback_bcMap (OSh s) (OSh s ⧸ mSh s))

/-- `X ×_A O^sh` is quasi-compact. Registered as an instance. -/
instance instCompactSpaceCarrierCarrierCommRingCatXO : CompactSpace (XO D s) :=
  QuasiCompact.compactSpace_of_compactSpace (πO D s)

/-- `X ×_A O^sh` is quasi-separated. Registered as an instance. -/
instance instQuasiSeparatedSpaceCarrierCarrierCommRingCatXO : QuasiSeparatedSpace (XO D s) :=
  quasiSeparatedSpace_of_quasiSeparated (πO D s)

end Fibres

section Step1

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))

/-- The corresponding identification of `Ext` groups. -/
def yshEquivXO (q : ℕ) (F : SmallEtaleAbelianSheaf D.X) :
    Ext (freeSheaf (Scheme.smallEtaleTopology (ShStalk.Ysh s D.f))
        (ProLim.topEt (ShStalk.Ysh s D.f)))
      ((pstar (ShStalk.psh s D.f)).obj F) q ≃+
    Ext (freeSheaf (smallEtaleSiteTopology (XO D s)) (topEtale _))
      ((smallEtalePullback (pO D s)).obj F) q :=
  let p := ShStalk.psh s D.f
  let e := (yshIsoXO D s).hom
  let φ₁ : (pstar p).obj F ≅ (smallEtalePullback p).obj F := (CohPb.pstarIso p).app F
  let φ₂ : (smallEtalePullback e).obj ((smallEtalePullback p).obj F) ≅
      (smallEtalePullback (pO D s)).obj F :=
    ((smallEtalePullbackComp e p).app F).symm ≪≫
      eqToIso (congrArg (fun g ↦ (smallEtalePullback g).obj F) (yshIsoXO_hom_psh D s))
  (AddEquiv.ofBijective (CohColim.push φ₁.hom)
      (CohPb.ext_postcomp_bijective φ₁ q)).trans <|
    (extResIsoEquiv e ((smallEtalePullback p).obj F) q).trans (extIsoEquiv φ₂ q)

end Step1

section Steps

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))

end Steps

section Final

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))

end Final

end WeilConjectures.P1Proper.ElemFib


