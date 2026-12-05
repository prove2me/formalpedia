-- Prove2me | Definitions.hex_be.hex_5b.Def_WeilConjectures_P1Proper_TorsorClassPullbackHeavy
-- name    : WeilConjectures_P1Proper_TorsorClassPullbackHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T10:06:14.709849+00:00
-- url     : https://prove2.me/theorems/be5bff0e-3e52-5f08-aa44-a458260eac69
-- title:
--   The class of a torsor is unique and detects sections
-- statement:
--   For a scheme $X$ and an abelian group $M$, $H^1(X,M)$ (Lean `H1 X M`) is $\operatorname{Ext}^1(\mathbb Z[X],M_X)$ on $X_{\text{ét}}$; a finite étale $M$-torsor over $X$ (Lean `FEtTorsor X M`) is a finite étale surjective $p:E\to X$ with an action of $M$ by $X$-automorphisms which is free and transitive on connected points. The class of a finite étale torsor is unique, and it vanishes if and only if the torsor has a section.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 4.3 (tag 03AJ) and its proof, p. 4. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_22.hex_15.Def_WeilConjectures_P1Proper_TorsorClassRealHeavy
import Definitions.hex_7b.hex_a0.Def_WeilConjectures_P1Proper_TorsorClassPullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The class of a torsor is unique and detects sections -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian FiniteFields.Etale

namespace WeilConjectures.P1Proper.TorsorClass

open Torsor0A5G WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}} {M : Ab.{u + 1}}

namespace ClassOf

theorem unique {P : FEtTorsor X M} {ξ ξ' : H1 X M} (h : ClassOf X M P ξ)
    (h' : ClassOf X M P ξ') : ξ = ξ' := by
  obtain ⟨S, hS, e, s, ⟨R⟩, rfl⟩ := h
  obtain ⟨S', hS', e', s', ⟨R'⟩, rfl⟩ := h'
  rw [R.cls_eq R']

theorem eq_zero_iff {P : FEtTorsor X M} {ξ : H1 X M} (h : ClassOf X M P ξ) :
    ξ = 0 ↔ ∃ σ : X ⟶ P.E, σ ≫ P.p = 𝟙 X := by
  obtain ⟨S, hS, e, s, ⟨R⟩, rfl⟩ := h
  rw [← toH1_zero, toH1_injective.eq_iff]
  exact R.cls_eq_zero_iff_section

end ClassOf

variable {Y : Scheme.{u}} (g : Y ⟶ X)

variable {P : FEtTorsor X M} {Q : FEtTorsor Y M} (φ : Q.E ⟶ P.E)
  (hw : φ ≫ P.p = Q.p ≫ g) (hact : ∀ m, Q.act m ≫ φ = φ ≫ P.act m)

variable {S : ShortComplex (SmallEtaleAbelianSheaf X)} {hS : S.ShortExact} {e : S.X₁ ≅ LCM X M}
  {s : ToType (S.X₃.obj.obj (op (topEtale X)))}

end WeilConjectures.P1Proper.TorsorClass


