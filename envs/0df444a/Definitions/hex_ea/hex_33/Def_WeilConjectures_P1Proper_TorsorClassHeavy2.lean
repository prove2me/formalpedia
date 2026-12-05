-- Prove2me | Definitions.hex_ea.hex_33.Def_WeilConjectures_P1Proper_TorsorClassHeavy2
-- name    : WeilConjectures_P1Proper_TorsorClassHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:44:26.062159+00:00
-- url     : https://prove2.me/theorems/ea336500-9c10-5135-8817-b17e8e6f8dce
-- title:
--   The class map of finite étale torsors
-- statement:
--   For a scheme $X$ and an abelian group $M$, $H^1(X,M)$ (Lean `H1 X M`) is $\operatorname{Ext}^1(\mathbb Z[X],M_X)$ on $X_{\text{ét}}$; a finite étale $M$-torsor over $X$ (Lean `FEtTorsor X M`) is a finite étale surjective $p:E\to X$ with an action of $M$ by $X$-automorphisms which is free and transitive on connected points. `TorsorClassHyp M` says that there are maps $\mathrm{cl}_X$ from finite étale $M$-torsors over $X$ to $H^1(X,M)$, for all schemes $X$, which are surjective, vanish exactly on the torsors with a section, and are compatible with pullback along equivariant cartesian squares (Lean `TorsorClass`). For $M$ finite, the class map `cl` satisfies `TorsorClass`; hence `TorsorClassHyp M` holds.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 4.3 (tag 03AJ) and its proof, p. 4. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8a.hex_0b.Def_WeilConjectures_P1Proper_TorsorClassHeavy1
import Definitions.hex_be.hex_5b.Def_WeilConjectures_P1Proper_TorsorClassPullbackHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The class map of finite étale torsors -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian FiniteFields.Etale

namespace WeilConjectures.P1Proper.TorsorClass

open Torsor0A5G WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU WeilConjectures.P1Proper.FFaith

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}} {M : Ab.{u + 1}} [Finite M]

theorem torsorClass_cl (M : Ab.{u + 1}) [Finite M] : TorsorClass M (fun X ↦ cl X M) where
  surj X ξ := by
    obtain ⟨P, hP⟩ := ClassOf.exists_torsor ξ
    exact ⟨P, (classOf_cl P).unique hP⟩
  eq_zero_iff X P := (classOf_cl P).eq_zero_iff
  pullback X Y g P Q φ hφ hact :=
    (classOf_cl Q).unique ((classOf_cl P).pullback g φ hφ.w hact)

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [HenselianLocalRing A]
  {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of A)) [IsProper f] (N : Ab.{u + 1}) [Finite N]

end WeilConjectures.P1Proper.TorsorClass


