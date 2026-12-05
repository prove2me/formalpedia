-- Prove2me | Definitions.hex_1d.hex_42.Def_WeilConjectures_P1Proper_TorsorClass
-- name    : WeilConjectures_P1Proper_TorsorClass
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:11:22.904542+00:00
-- url     : https://prove2.me/theorems/1d420bba-a738-5650-8aae-4dd7744d4566
-- title:
--   The class of a finite étale torsor
-- statement:
--   For a scheme $X$ and an abelian group $M$, $H^1(X,M)$ (Lean `H1 X M`) is $\operatorname{Ext}^1(\mathbb Z[X],M_X)$ on $X_{\text{ét}}$; a finite étale $M$-torsor over $X$ (Lean `FEtTorsor X M`) is a finite étale surjective $p:E\to X$ with an action of $M$ by $X$-automorphisms which is free and transitive on connected points. `cl X M P`: the class in $H^1(X,M)$ of a finite étale $M$-torsor $P$, chosen through a realization in a short exact sequence; it satisfies `ClassOf`.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 4.3 (tag 03AJ) and its proof, p. 4. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5d.hex_65.Def_WeilConjectures_P1Proper_TorsorClassGlue

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The class of a finite étale torsor -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian FiniteFields.Etale

namespace WeilConjectures.P1Proper.TorsorClass

open Torsor0A5G WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU WeilConjectures.P1Proper.FFaith

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}} {M : Ab.{u + 1}} [Finite M]

/-- The class in `H¹(X, M)` of a finite étale `M`-torsor. -/
def cl (X : Scheme.{u}) (M : Ab.{u + 1}) (P : FEtTorsor X M) : H1 X M :=
  (ClassOf.exists_classOf P).choose

lemma classOf_cl (P : FEtTorsor X M) : ClassOf X M P (cl X M P) :=
  (ClassOf.exists_classOf P).choose_spec

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [HenselianLocalRing A]
  {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of A)) [IsProper f] (N : Ab.{u + 1}) [Finite N]

end WeilConjectures.P1Proper.TorsorClass


