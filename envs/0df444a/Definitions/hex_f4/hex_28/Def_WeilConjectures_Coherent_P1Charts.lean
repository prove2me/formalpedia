-- Prove2me | Definitions.hex_f4.hex_28.Def_WeilConjectures_Coherent_P1Charts
-- name    : WeilConjectures_Coherent_P1Charts
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:13:43.121164+00:00
-- url     : https://prove2.me/theorems/f4280128-17c4-57ee-b61d-3b24c4ea526a
-- title:
--   The standard affine charts of $\mathbb P^1_A$ and their rings of sections
-- statement:
--   Let $A$ be a commutative ring and $\mathbb P^1_A$ the projective line, with its two standard charts $\iota_U,\iota_V:\operatorname{Spec}A[X]\to\mathbb P^1_A$. Write $A[X,X^{-1}]$ for the Laurent ring (`LaurentRing A`, the localization of $A[X]$ away from $X$) and `invMap A`$:A[X]\to A[X,X^{-1}]$ for $X\mapsto X^{-1}$.
--
--   - `chartΓIso`: for an open immersion $f:\operatorname{Spec}R\to Z$, the ring of sections of $Z$ over the image of $f$ is isomorphic to $R$; `chartΓIso_inv_res` describes restriction between two such charts.
--   - `swapEquiv`: the automorphism of $A[X,X^{-1}]$ exchanging $X$ and $X^{-1}$; `isLocalization_invMap`: through `invMap`, $A[X,X^{-1}]$ is also the localization of $A[X]$ away from $X$.
--   - `jW`: the open immersion $\operatorname{Spec}A[X,X^{-1}]\to\mathbb P^1_A$ onto the overlap of the two charts, factoring through both (`jW_eq_U`, `jW_eq_V`).
--   - `opU`, `opV`, `opW`: the opens $U$, $V$ and $W$ of $\mathbb P^1_A$; $U\cup V=\mathbb P^1_A$, $W=U\cap V$, and $V$ is affine.
--   - `ψU`, `ψV`, `ψW`: the ring isomorphisms $A[X]\cong\Gamma(U)$, $A[X]\cong\Gamma(V)$, $A[X,X^{-1}]\cong\Gamma(W)$ (registered as isomorphisms), with restriction from $U$ (resp. $V$) to $W$ given by the inclusion (resp. by `invMap`).
--
--   **Formalization Note.** The instances `instIsOpenImmersionJW`, `instIsIsoCommRingCatpsiU`, `instIsIsoCommRingCatpsiV` and `instIsIsoCommRingCatpsiW` record that `jW` is an open immersion and that `ψU`, `ψV`, `ψW` are isomorphisms.
-- source:
--   Stacks Project, chapter Constructions of Schemes (chapter PDF compiled 2026-07-14), Section 13 (Projective space), Lemma 13.1 (tag 01NE), p. 28. The two-chart description of the projective line used here is the standard one. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_56.hex_04.Def_WeilConjectures_Coherent_P1Basic
import Definitions.hex_7f.hex_82.Def_WeilConjectures_ProjectiveLine

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The standard affine charts of $\mathbb P^1_A$ and their rings of sections -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Polynomial

namespace WeilConjectures.P1Coherent

open ProjLine

universe u

section chart

variable {Z : Scheme.{u}}

/-- The ring of sections of `Z` over the image of an open immersion `Spec R → Z` is isomorphic to `R`. -/
def chartΓIso {R : CommRingCat.{u}} (f : Spec R ⟶ Z) [IsOpenImmersion f] : Γ(Z, f ''ᵁ ⊤) ≅ R :=
  f.appIso ⊤ ≪≫ Scheme.ΓSpecIso R

theorem appLE_top_top {X Y : Scheme.{u}} (f : X ⟶ Y) (e) : f.appLE ⊤ ⊤ e = f.appTop :=
  Scheme.Hom.appLE_eq_app f

theorem chartΓIso_inv_res {R S : CommRingCat.{u}} (h : Spec R ⟶ Z) [IsOpenImmersion h]
    (g : Spec S ⟶ Z) [IsOpenImmersion g] (φ : R ⟶ S) (hg : Spec.map φ ≫ h = g)
    (hle : g ''ᵁ ⊤ ≤ h ''ᵁ ⊤) :
    (chartΓIso h).inv ≫ Z.presheaf.map (homOfLE hle).op = φ ≫ (chartΓIso g).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  simp only [chartΓIso, Iso.trans_hom, Scheme.Hom.appIso_hom']
  subst hg
  rw [← Category.assoc, Scheme.Hom.map_appLE,
    ← Scheme.Hom.appLE_comp_appLE (Spec.map φ) h (h ''ᵁ ⊤) ⊤ ⊤ (h.preimage_image_eq ⊤).ge le_top,
    appLE_top_top, Category.assoc, Scheme.ΓSpecIso_naturality]
  exact (Category.assoc _ _ _).symm

end chart

section laurent

variable (A : Type u) [CommRing A]

/-- The automorphism of the Laurent ring exchanging `X` and `X⁻¹`. -/
def swapEquiv : LaurentRing A ≃+* LaurentRing A :=
  RingEquiv.ofRingHom (swap A) (swap A) (RingHom.ext fun w ↦ swap_swap A w)
    (RingHom.ext fun w ↦ swap_swap A w)

theorem isLocalization_invMap :
    @IsLocalization.Away A[X] _ X (LaurentRing A) _ (invMap A).toAlgebra := by
  have h := (IsLocalization.isLocalization_iff_of_ringEquiv (Submonoid.powers (X : A[X]))
    (swapEquiv A)).mp inferInstance
  have heq : (swapEquiv A).toRingHom.comp (algebraMap A[X] (LaurentRing A)) = invMap A :=
    RingHom.ext fun p ↦ by exact swap_algebraMap A p
  rw [heq] at h
  exact h

end laurent

namespace P1Open

open CommRingCat (ofHom)

attribute [local instance] ULift.algebra'

variable (A : Type u) [CommRing A]

/-- The open immersion of `Spec A[X, X⁻¹]` onto the overlap of the two standard charts of the projective line. -/
def jW : Spec (.of (LaurentRing A)) ⟶ P1 A :=
  (P1.interIso A).inv ≫ pullback.fst _ _ ≫ P1.ιU A

/-- `jW` is an open immersion. Registered as an instance. -/
instance instIsOpenImmersionJW : IsOpenImmersion (jW A) := by unfold jW; infer_instance

theorem jW_eq_U : Spec.map (ofHom (algebraMap A[X] (LaurentRing A))) ≫ P1.ιU A = jW A := by
  rw [jW, ← Category.assoc]
  congr 1
  rw [Iso.eq_inv_comp]
  exact ProjLine.interIso_hom_algebraMap (ULift.{u} ℤ) A

theorem jW_eq_V : Spec.map (ofHom (invMap A)) ≫ P1.ιV A = jW A := by
  rw [jW, pullback.condition, ← Category.assoc]
  congr 1
  rw [Iso.eq_inv_comp]
  exact ProjLine.interIso_hom_invMap (ULift.{u} ℤ) A

/-- The image of the first standard chart of the projective line. -/
abbrev opU : (P1 A).Opens := P1.ιU A ''ᵁ ⊤

/-- The image of the second standard chart of the projective line. -/
abbrev opV : (P1 A).Opens := P1.ιV A ''ᵁ ⊤

/-- The image of `jW`, the overlap of the two standard charts. -/
abbrev opW : (P1 A).Opens := jW A ''ᵁ ⊤

theorem opU_sup_opV : opU A ⊔ opV A = ⊤ := by
  simp only [opU, opV, Scheme.Hom.image_top_eq_opensRange]
  exact P1.opensRange_sup A

theorem opW_le_opU : opW A ≤ opU A := by
  rintro x ⟨y, -, rfl⟩
  refine ⟨Spec.map (ofHom (algebraMap A[X] (LaurentRing A))) y, trivial, ?_⟩
  rw [← jW_eq_U]
  rfl

theorem opW_le_opV : opW A ≤ opV A := by
  rintro x ⟨y, -, rfl⟩
  refine ⟨Spec.map (ofHom (invMap A)) y, trivial, ?_⟩
  rw [← jW_eq_V]
  rfl

theorem opW_eq_inf : opW A = opU A ⊓ opV A := by
  apply le_antisymm (le_inf (opW_le_opU A) (opW_le_opV A))
  rintro x ⟨⟨u, -, rfl⟩, ⟨v, -, hv⟩⟩
  have hx : (P1.ιU A) u ∈ Set.range (pullback.fst (P1.ιU A) (P1.ιV A) ≫ P1.ιU A) := by
    rw [IsOpenImmersion.range_pullback_to_base_of_left]
    exact ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
  obtain ⟨p, hp⟩ := hx
  refine ⟨(P1.interIso A).hom p, trivial, ?_⟩
  change ((P1.interIso A).hom ≫ jW A) p = _
  rw [jW, Iso.hom_inv_id_assoc]
  exact hp

theorem isAffineOpen_opV : IsAffineOpen (opV A) :=
  (isAffineOpen_top _).image_of_isOpenImmersion _

/-- The ring isomorphism from `A[X]` to the sections of the projective line over `opU`. -/
def ψU : CommRingCat.of A[X] ⟶ Γ(P1 A, opU A) := (chartΓIso (P1.ιU A)).inv

/-- The ring isomorphism from `A[X]` to the sections of the projective line over `opV`. -/
def ψV : CommRingCat.of A[X] ⟶ Γ(P1 A, opV A) := (chartΓIso (P1.ιV A)).inv

/-- The ring isomorphism from the Laurent ring to the sections of the projective line over `opW`. -/
def ψW : CommRingCat.of (LaurentRing A) ⟶ Γ(P1 A, opW A) := (chartΓIso (jW A)).inv

/-- `ψU` is an isomorphism. Registered as an instance. -/
instance instIsIsoCommRingCatpsiU : IsIso (ψU A) := by unfold ψU; infer_instance
/-- `ψV` is an isomorphism. Registered as an instance. -/
instance instIsIsoCommRingCatpsiV : IsIso (ψV A) := by unfold ψV; infer_instance
/-- `ψW` is an isomorphism. Registered as an instance. -/
instance instIsIsoCommRingCatpsiW : IsIso (ψW A) := by unfold ψW; infer_instance

theorem ψV_res :
    ψV A ≫ (P1 A).presheaf.map (homOfLE (opW_le_opV A)).op = ofHom (invMap A) ≫ ψW A :=
  chartΓIso_inv_res _ _ _ (jW_eq_V A) _

end P1Open

end WeilConjectures.P1Coherent


