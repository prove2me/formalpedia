-- Prove2me | Definitions.hex_5c.hex_17.Def_WeilConjectures_Etale_OShLiftOut
-- name    : WeilConjectures_Etale_OShLiftOut
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T06:57:10.488152+00:00
-- url     : https://prove2.me/theorems/5c17c4e6-da39-5800-a193-c2be997df98a
-- title:
--   Stage maps into a henselian ring from étale neighbourhoods of a geometric point
-- statement:
--   Let $R$ be a ring and $s:\operatorname{Spec}\Omega\to\operatorname{Spec}R$ a geometric point with $\Omega$ separably closed.
--   - `stageAlg s V`: the ring map $R\to\Gamma(V,\mathcal O)$ of an étale neighbourhood $V$ of $s$ (étale when $V$ is affine); `ptR s`: the map $R\to\Omega$ of $s$.
--   - Given a henselian pair $(C,J)$ over $R$ and an injective $\varepsilon:C/J\to\Omega$ compatible with $s$ whose image contains the values at $s$ of all functions on affine neighbourhoods: `εEquiv` identifies $C/J$ with the image of $\varepsilon$, and `stageSecSh`, `stageSecShAlg` give the $R$-algebra maps $\Gamma(V,\mathcal O)\to C/J$ evaluating at $s$.
--   - `specANbhd`: the affine neighbourhood $\operatorname{Spec}R'$ given by an étale $\operatorname{Spec}R'\to\operatorname{Spec}R$ with a lift of $s$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_27.hex_6d.Def_WeilConjectures_Etale_PairHenselizationLiftOut
import Definitions.hex_65.hex_8f.Def_WeilConjectures_Etale_StrictHenselizationLimit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stage maps into a henselian ring from étale neighbourhoods of a geometric point -/

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped TensorProduct

namespace WeilConjectures.Etale

open WeilConjectures.Etale.Henselization

section LiftOutSh

variable {R : Type} [CommRing R] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ Spec (.of R))

/-- The ring map from `R` to the global functions of an étale neighbourhood. -/
def stageAlg (V : Nbhd s) : R →+* Γ(V.1.left, ⊤) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ V.1.hom.appTop).hom

/-- The ring map `R → Ω` of the geometric point. -/
def ptR : R →+* Ω := (Spec.preimage s).hom

lemma evalAt_stageAlg (V : Nbhd s) (r : R) :
    (evalAt s V).hom (stageAlg s V r) = ptR s r := by
  have hw : V.2.left ≫ V.1.hom = s := V.2.w.trans (Category.comp_id s)
  change ((Scheme.ΓSpecIso (.of R)).inv ≫ V.1.hom.appTop ≫ V.2.left.appTop ≫
    (Scheme.ΓSpecIso (.of Ω)).hom).hom r = (Spec.preimage s).hom r
  rw [appTop_comp_assoc]
  have e : (Scheme.ΓSpecIso (.of R)).inv ≫ (V.2.left ≫ V.1.hom).appTop ≫
      (Scheme.ΓSpecIso (.of Ω)).hom = Spec.preimage s := by
    have hw' : (V.2.left ≫ V.1.hom).appTop = s.appTop := congrArg Scheme.Hom.appTop hw
    rw [hw']
    conv_lhs => rw [← Spec.map_preimage s]
    rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  exact congrArg (fun q ↦ (CommRingCat.Hom.hom q) r) e

lemma stageAlg_etale (V : Nbhd s) [IsAffine V.1.left] : (stageAlg s V).Etale := by
  have : IsAffine ((𝟭 Scheme).obj V.1.left) := ‹_›
  have : IsAffine ((Functor.fromPUnit (Spec (CommRingCat.of R))).obj V.1.right) :=
    (inferInstance : IsAffine (Spec (CommRingCat.of R)))
  have h1 : V.1.hom.appTop.hom.Etale := HasRingHomProperty.appTop (P := @AlgebraicGeometry.Etale)
    V.1.hom V.1.prop
  exact RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm.bijective)
    h1

variable {C : Type} [CommRing C] [Algebra R C] (J : Ideal C) [HenselianRing C J]
  (ε : C ⧸ J →+* Ω) (hε : Function.Injective ε)
  (hcomp : ∀ r : R, ε (Ideal.Quotient.mk J (algebraMap R C r)) = ptR s r)
  (hrange : ∀ (V : ANbhd s) (b : Γ(V.1.1.left, ⊤)), (evalAt s V.1).hom b ∈ ε.range)

/-- `C/J` identified with the image of the injective map `ε`. -/
def εEquiv : C ⧸ J ≃+* ε.range :=
  RingEquiv.ofBijective ε.rangeRestrict ⟨fun x y h ↦ hε (congrArg Subtype.val h),
    ε.rangeRestrict_surjective⟩

lemma ε_εEquiv_symm (z : ε.range) : ε ((εEquiv J ε hε).symm z) = z := by
  have := congrArg Subtype.val ((εEquiv J ε hε).apply_symm_apply z)
  exact this

/-- Evaluation at the geometric point, as a map from a neighbourhood's functions to `C/J`. -/
def stageSecSh (V : ANbhd s) : Γ(V.1.1.left, ⊤) →+* C ⧸ J :=
  (εEquiv J ε hε).symm.toRingHom.comp ((evalAt s V.1).hom.codRestrict ε.range (hrange V))

lemma ε_stageSecSh (V : ANbhd s) (b : Γ(V.1.1.left, ⊤)) :
    ε (stageSecSh s J ε hε hrange V b) = (evalAt s V.1).hom b :=
  ε_εEquiv_symm J ε hε _

/-- Evaluation at the geometric point as an `R`-algebra map to `C/J`. -/
def stageSecShAlg (V : ANbhd s) :
    letI := (stageAlg s V.1).toAlgebra
    Γ(V.1.1.left, ⊤) →ₐ[R] C ⧸ J :=
  letI := (stageAlg s V.1).toAlgebra
  { stageSecSh s J ε hε hrange V with
    commutes' := fun r ↦ hε ((ε_stageSecSh s J ε hε hrange V _).trans
      ((evalAt_stageAlg s V.1 r).trans (hcomp r).symm)) }

/-- The affine étale neighbourhood given by an étale `Spec R' → Spec R` with a lift of the point. -/
def specANbhd (R' : CommRingCat) (g : Spec R' ⟶ Spec (.of R)) [AlgebraicGeometry.Etale g]
    (ψ : R' ⟶ CommRingCat.of Ω) (h : Spec.map ψ ≫ g = s) : ANbhd s :=
  ⟨specNbhd s R' g ψ h, (inferInstance : IsAffine (Spec R'))⟩

end LiftOutSh

section Uniq

variable {R : Type} [CommRing R] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ Spec (.of R)) {C : Type} [CommRing C] [Algebra R C] (J : Ideal C)
  [HenselianRing C J]

end Uniq

end WeilConjectures.Etale


