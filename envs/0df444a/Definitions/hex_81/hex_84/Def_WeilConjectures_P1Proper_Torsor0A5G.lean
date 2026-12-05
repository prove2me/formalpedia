-- Prove2me | Definitions.hex_81.hex_84.Def_WeilConjectures_P1Proper_Torsor0A5G
-- name    : WeilConjectures_P1Proper_Torsor0A5G
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:22:15.186511+00:00
-- url     : https://prove2.me/theorems/8184d12f-c2c7-5089-ba86-ee5bebe98026
-- title:
--   First cohomology with finite coefficients and finite étale torsors
-- statement:
--   For a scheme $X$ and an abelian group $M$, $H^1(X,M)$ (Lean `H1 X M`) is $\operatorname{Ext}^1(\mathbb Z[X],M_X)$ on $X_{\text{ét}}$; a finite étale $M$-torsor over $X$ (Lean `FEtTorsor X M`) is a finite étale surjective $p:E\to X$ with an action of $M$ by $X$-automorphisms which is free and transitive on connected points. `TorsorClassHyp M` says that there are maps $\mathrm{cl}_X$ from finite étale $M$-torsors over $X$ to $H^1(X,M)$, for all schemes $X$, which are surjective, vanish exactly on the torsors with a section, and are compatible with pullback along equivariant cartesian squares (Lean `TorsorClass`). The file introduces `H1`, `postcomp` (functoriality of $\operatorname{Ext}^1$ in the coefficients), `res1 g M`: $H^1(X,M)\to H^1(Y,M)$ for $g:Y\to X$, the structure `TorsorClass` and the proposition `TorsorClassHyp`.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 4.3 (tag 03AJ) and its proof, p. 4. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 85.1 (tag 0A5G), p. 160. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fd.hex_9a.Def_WeilConjectures_Etale_CohPullbackIso
import Definitions.hex_81.hex_19.Def_WeilConjectures_Etale_GabberRestriction
import Definitions.hex_a0.hex_66.Def_WeilConjectures_P1Proper_Torsor0A5GLift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # First cohomology with finite coefficients and finite étale torsors -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Abelian FiniteFields.Etale

namespace WeilConjectures.P1Proper.Torsor0A5G

open FFaith WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

/-- `H¹(X, M) = Ext¹(ℤ[X], M_X)`. -/
abbrev H1 (X : Scheme.{u}) (M : Ab.{u + 1}) : Type (u + 1) :=
  Ext (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) (const X M) 1

/-- Postcomposition on `Ext¹` from the free sheaf on the final object. -/
def postcomp {X : Scheme.{u}} {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G) :
    Ext (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) F 1 →+
      Ext (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) G 1 where
  toFun x := x.comp (Ext.mk₀ φ) (add_zero 1)
  map_zero' := by simp
  map_add' x y := by simp [Ext.add_comp]

/-- The restriction `H¹(X, M) → H¹(Y, M)` along `g : Y ⟶ X`. -/
def res1 {X Y : Scheme.{u}} (g : Y ⟶ X) (M : Ab.{u + 1}) : H1 X M →+ H1 Y M :=
  (postcomp (constIso g M).hom).comp (GabberAffine.res g (const X M) 1)

/-- A class map from finite étale torsors to `H¹` which is surjective, detects sections and commutes with pullback. -/
structure TorsorClass (M : Ab.{u + 1}) (cl : ∀ X : Scheme.{u}, FEtTorsor X M → H1 X M) :
    Prop where

  surj : ∀ X, Function.Surjective (cl X)

  eq_zero_iff : ∀ X (P : FEtTorsor X M), cl X P = 0 ↔ ∃ s : X ⟶ P.E, s ≫ P.p = 𝟙 X

  pullback : ∀ (X Y : Scheme.{u}) (g : Y ⟶ X) (P : FEtTorsor X M) (Q : FEtTorsor Y M)
    (φ : Q.E ⟶ P.E), IsPullback φ Q.p P.p g → (∀ m, Q.act m ≫ φ = φ ≫ P.act m) →
      cl Y Q = res1 g M (cl X P)

/-- Existence of a class map with the properties of `TorsorClass`. -/
def TorsorClassHyp (M : Ab.{u + 1}) [Finite M] : Prop :=
  ∃ cl : ∀ X : Scheme.{u}, FEtTorsor X M → H1 X M, TorsorClass M cl

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [HenselianLocalRing A]
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A)) [IsProper f]
  (M : Ab.{u + 1}) [Finite M]

end WeilConjectures.P1Proper.Torsor0A5G


