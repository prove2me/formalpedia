-- Prove2me | Definitions.hex_c3.hex_a4.Def_WeilConjectures_Etale_RSL_RelStepConclusionAt
-- name    : WeilConjectures_Etale_RSL_RelStepConclusionAt
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T18:39:09.30593+00:00
-- url     : https://prove2.me/theorems/c3a47a6d-dd32-5fd8-b1e5-ac93ddfcb659
-- title:
--   Strict henselization as a colimit, and the conclusion of the relative step
-- statement:
--   **Relative step.** Let $\ell$ be a prime, $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$, $D$ an elementary fibration datum over $B$ ($f:X\to\operatorname{Spec}B$ with a finite $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$), $e:W\to X$ an open immersion, $j_0:W_0\to W$ étale, $\varphi:B\to B'$ a ring map, $\nu\in\mathbb N$ and $w_0\in W_0$. For étale $v:V\to T$ write $\Lambda_{V}=v_!v^*\Lambda_\nu$, and $R^qf'_!$ for the compactly supported higher direct images of the base change $W_{B'}\to\operatorname{Spec}B'$. `RelStepConclusionAt` states that there are an affine scheme $U_2$, étale over $W_{0,B'}$, and a point $u_2\in U_2$ over $w_0$, such that the map $R^qf'_!\Lambda_{U_2}\to R^qf'_!\Lambda_{W_{0,B'}}$ induced by $U_2\to W_{0,B'}$ is zero for $q\neq 2$ and, for $q=2$, factors as $\alpha:R^2f'_!\Lambda_{U_2}\to\Lambda_{\operatorname{Spec}B'}$ followed by a monomorphism $\beta:\Lambda_{\operatorname{Spec}B'}\to R^2f'_!\Lambda_{W_{0,B'}}$.
--
--   **Strict henselization.** For a geometric point $s$ of $\operatorname{Spec}B$, `Rf s` is the diagram of rings of sections of the étale neighbourhoods of $s$ in a chosen cofinal family, `phi s i` the ring map from $B$, `psi s i` the map to the strict henselization $\mathcal O^{sh}$, and `coc s` the resulting cocone, which is a colimit cocone (`isColimitCoc`).
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVIII, 1.6.9 (reduction by passage to the limit), PDF p. 361. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 33.2 (tag 03PS): the étale local ring as a colimit over étale neighbourhoods, p. 45. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d9.hex_35.Def_WeilConjectures_PoincareDuality_FundSuccCore

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Strict henselization as a colimit, and the conclusion of the relative step -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc

/-- The conclusion of the relative step at a point `w₀`: after base change to `B'`, an affine étale neighbourhood on which the generator map vanishes off degree two and factors through a monomorphism from the constant sheaf in degree two. -/
def WeilConjectures.Etale.RelStepConclusionAt (ℓ : ℕ) [Fact ℓ.Prime] {B : Type} [CommRing B]
    (D : WeilConjectures.P1Proper.ElemFib.ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X)
    [IsOpenImmersion e] {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [Etale j₀] {B' : Type} [CommRing B']
    (φ : B →+* B') (ν : ℕ) (w₀ : W₀) : Prop :=
  ∃ (U₂ : Scheme.{0}) (j₂ : U₂ ⟶ bcW₀ D e j₀ φ) (_ : Etale j₂) (u₂ : U₂),
    IsAffine U₂ ∧ pullback.fst j₀ _ (j₂ u₂) = w₀ ∧
    (∀ q, q ≠ 2 → (bcHigher D e φ q).map (shriekGenMap ℓ (bcJ₀ D e j₀ φ) j₂ ν) = 0) ∧
    ∃ (α : (bcHigher D e φ 2).obj (shriekGen ℓ (j₂ ≫ bcJ₀ D e j₀ φ) ν) ⟶
        shriekGen ℓ (𝟙 (Spec (.of B'))) ν)
      (β : shriekGen ℓ (𝟙 (Spec (.of B'))) ν ⟶
        (bcHigher D e φ 2).obj (shriekGen ℓ (bcJ₀ D e j₀ φ) ν)),
      Mono β ∧ α ≫ β = (bcHigher D e φ 2).map (shriekGenMap ℓ (bcJ₀ D e j₀ φ) j₂ ν)

namespace WeilConjectures.Etale.RSL

open Opposite WeilConjectures.Etale.ShStalk

section Stage

variable {B : Type} [CommRing B] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ Spec (.of B))

/-- The diagram of rings of sections of the chosen étale neighbourhoods of the geometric point `s`. -/
abbrev Rf : (I₀ s)ᵒᵖ ⥤ CommRingCat.{0} := (J₀ s).op ⋙ shDiagram s

/-- The ring map from `B` to the ring of sections of an étale neighbourhood. -/
def phi (i : I₀ s) : B →+* ((Rf s).obj (op i)) :=
  ((Scheme.ΓSpecIso (.of B)).inv ≫ ((J₀ s).obj i).1.hom.appTop).hom

/-- The map from the ring of sections of an étale neighbourhood to the strict henselization. -/
abbrev psi (i : I₀ s) : (Rf s).obj (op i) ⟶ OSh s :=
  colimit.ι (shDiagram s) (op ((J₀ s).obj i))

/-- The cocone from the rings of sections of the chosen neighbourhoods to the strict henselization. -/
abbrev coc : Cocone (Rf s) := (colimit.cocone (shDiagram s)).whisker (J₀ s).op

/-- The strict henselization is the colimit of the rings of sections of the chosen neighbourhoods. -/
def isColimitCoc : IsColimit (coc s) :=
  (Functor.Final.isColimitWhiskerEquiv (J₀ s).op _).symm (colimit.isColimit _)

end Stage

end WeilConjectures.Etale.RSL


