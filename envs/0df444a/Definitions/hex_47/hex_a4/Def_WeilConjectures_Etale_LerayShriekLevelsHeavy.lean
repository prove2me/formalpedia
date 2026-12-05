-- Prove2me | Definitions.hex_47.hex_a4.Def_WeilConjectures_Etale_LerayShriekLevelsHeavy
-- name    : WeilConjectures_Etale_LerayShriekLevelsHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T22:52:53.315384+00:00
-- url     : https://prove2.me/theorems/47a43ed3-a204-5def-8ec8-455d5d8c1de9
-- title:
--   The Leray corner isomorphism in top degrees
-- statement:
--   For models $(j,p)$, $(k,q)$, $(i,r)$ over a perfect field with $pj=qkri$, locally projective proper parts, fibres of $qk$ of dimension $\le d$, $\ell$ invertible, and a diagram $G$ of sheaves whose $R(i,r)_!G$ is concentrated in degrees $\le 2e$ with $\ell$-primary torsion cohomology: `lerayShriekLevels` is the corner isomorphism $H^{2(d+e)}R(j,p)_!G\cong H^{2d}R(k,q)_!\,H^{2e}R(i,r)_!G$ of the Leray spectral sequence, and `lerayShriekCorner` the same isomorphism written with the functors $R^n(\,\cdot\,)_!$ on sheaves.\n\n**Formalization Note.** This bundle holds only these isomorphisms; its body is expensive to elaborate, so it is kept apart and the statements that use it import it from here.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.8, pp. 216–217; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.7, p. 357. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a0.hex_1b.Def_WeilConjectures_PoincareDuality_TraceFKLerayProjectiveEdgeNatHeavy
import Definitions.hex_c4.hex_e6.Def_WeilConjectures_Etale_LerayShriekLevels

attribute [local instance] WeilConjectures.Etale.cornerShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Leray corner isomorphism in top degrees -/

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram lerayProjectiveEdgeNatIso exactPlusSingleNatIso shriekHigherNatIso derivedShriekHigher)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- The corner isomorphism `H^{2(d+e)} R(j, p)_! G ≅ H^{2d} R(k, q)_! H^{2e} R(i, r)_! G` of the Leray spectral sequence. -/
def lerayShriekLevels {K : Type} [Field K] [PerfectField K] {X Y S P Q M : Scheme.{0}}
    (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [IsLocallyNoetherian S]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) (d e ℓ : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d) (hS : IsUnit (ℓ : Γ(S, ⊤)))
    {D : Type*} [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X)
    (hG : LerayLevelDiagram (G ⋙ DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf X) 0))
    [∀ x, ((lerayShriekAb i r).obj ((G ⋙ DerivedCategory.Plus.singleFunctor _ 0).obj x)).IsLE
      ((2 * e : ℕ) : ℤ)]
    (ht : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((DerivedCategory.Plus.homologyFunctor _ a).obj
      ((lerayShriekAb i r).obj ((G ⋙ DerivedCategory.Plus.singleFunctor _ 0).obj x))) = 0) :
    G ⋙ derivedShriekHigher j p (2 * ((d : ℤ) + (e : ℤ))) ≅
      G ⋙ derivedShriekHigher i r (2 * (e : ℤ)) ⋙ derivedShriekHigher k q (2 * (d : ℤ)) := by
  let E := G ⋙ DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf X) 0
  have he' : (((2 * e : ℕ) : ℤ)) = 2 * (e : ℤ) := by push_cast; rfl
  let a := lerayProjectiveEdgeNatIso w j p k q i r hp hq hr h d (2 * e) ℓ hd hS E hG ht
  have hsum : (((2 * e : ℕ) : ℤ)) + 2 * (d : ℤ) = 2 * ((d : ℤ) + (e : ℤ)) := by rw [he']; ring
  have h₁ := a
  rw [hsum, he'] at h₁
  let H := DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) (2 * (d : ℤ))
  let HY := DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf Y) (2 * (e : ℤ))
  let B := E ⋙ lerayShriekAb i r ⋙ HY
  let b := exactPlusSingleNatIso (shriek k) 0
  exact h₁ ≪≫ Functor.isoWhiskerLeft B
    (Functor.isoWhiskerRight b.symm (WeilConjectures.TraceFormula.Proj.derivedPush q ⋙ H))

set_option backward.isDefEq.respectTransparency.types false in

/-- The same corner isomorphism written with the functors `R^n(·)_!` on sheaves. -/
def lerayShriekCorner {K : Type} [Field K] [PerfectField K] {X Y S P Q M : Scheme.{0}}
    (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [IsLocallyNoetherian S]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) (d e ℓ : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d) (hS : IsUnit (ℓ : Γ(S, ⊤)))
    {D : Type*} [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X)
    (hG : LerayLevelDiagram (G ⋙ DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf X) 0))
    [∀ x, ((lerayShriekAb i r).obj ((G ⋙ DerivedCategory.Plus.singleFunctor _ 0).obj x)).IsLE
      ((2 * e : ℕ) : ℤ)]
    (ht : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((DerivedCategory.Plus.homologyFunctor _ a).obj
      ((lerayShriekAb i r).obj ((G ⋙ DerivedCategory.Plus.singleFunctor _ 0).obj x))) = 0) :
    G ⋙ RfShriek.higher j p (2 * (d + e)) ≅
      G ⋙ RfShriek.higher i r (2 * e) ⋙ RfShriek.higher k q (2 * d) := by
  let a := shriekHigherNatIso j p (2 * (d + e))
  let b := shriekHigherNatIso i r (2 * e)
  let c := shriekHigherNatIso k q (2 * d)
  have E := lerayShriekLevels w j p k q i r hp hq hr h d e ℓ hd hS G hG ht
  have hsum : (((2 * (d + e) : ℕ) : ℤ)) = 2 * ((d : ℤ) + (e : ℤ)) := by push_cast; rfl
  have hd' : (((2 * d : ℕ) : ℤ)) = 2 * (d : ℤ) := by push_cast; rfl
  have he' : (((2 * e : ℕ) : ℤ)) = 2 * (e : ℤ) := by push_cast; rfl
  rw [← hsum, ← he', ← hd'] at E
  exact Functor.isoWhiskerLeft _ a.symm ≪≫ E ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight b _ ≪≫
      Functor.isoWhiskerLeft _ c)

end WeilConjectures.Etale


