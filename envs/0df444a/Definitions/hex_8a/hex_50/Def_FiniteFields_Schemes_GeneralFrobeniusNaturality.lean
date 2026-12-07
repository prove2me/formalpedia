-- Prove2me | Definitions.hex_8a.hex_50.Def_FiniteFields_Schemes_GeneralFrobeniusNaturality
-- name    : FiniteFields_Schemes_GeneralFrobeniusNaturality
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T08:10:50.511748+00:00
-- url     : https://prove2.me/theorems/8a50fa36-9aa6-5e36-b4ad-2c384a47de52
-- title:
--   Naturality of the q-power Frobenius
-- statement:
--   Let $k$ be a finite field of characteristic $p$ and $m\in\mathbb N$. For every morphism $f\colon X\to Y$ of schemes over $\operatorname{Spec}k$, the $|k|^m$-power Frobenius endomorphisms satisfy $f\circ F_X=F_Y\circ f$.
--
--   This bundle contains only this statement. It complements the bundle `FiniteFields_Schemes_GeneralFrobenius`, which is not modified.
-- source:
--   Elementary; no published statement was used. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_4f.hex_d3.Def_FiniteFields_Dwork_Foundations
import Definitions.hex_85.hex_23.Def_FiniteFields_Schemes_GeneralFrobenius

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Naturality of the q-power Frobenius -/

open private FiniteFields.Schemes.qPowerFrobenius_app from Definitions.hex_85.hex_23.Def_FiniteFields_Schemes_GeneralFrobenius

noncomputable section

namespace FiniteFields.Schemes
open private qPowerFrobenius_app from Definitions.hex_85.hex_23.Def_FiniteFields_Schemes_GeneralFrobenius

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj

universe u

variable {k : Type u} [Field k] [Finite k]
variable (p : ℕ) [Fact p.Prime] [CharP k p]

theorem qPowerFrobenius_naturality {X Y : Over (Spec (.of k))} (f : X ⟶ Y) (m : ℕ) :
    qPowerFrobenius_over p X m ≫ f = f ≫ qPowerFrobenius_over p Y m := by
  ext1
  rw [Over.comp_left, Over.comp_left]
  change qPowerFrobenius p X m ≫ f.left = f.left ≫ qPowerFrobenius p Y m
  apply Scheme.Hom.ext (f := qPowerFrobenius p X m ≫ f.left)
    (g := f.left ≫ qPowerFrobenius p Y m) rfl
  intro U
  simp only [Scheme.Hom.comp_app]
  rw [Subsingleton.elim (eqToHom _).op (𝟙 _)]
  erw [X.left.presheaf.map_id]
  erw [Category.comp_id]
  apply CommRingCat.hom_ext
  ext a
  simp only [CommRingCat.comp_apply]
  erw [qPowerFrobenius_app]
  erw [CommRingCat.comp_apply]
  erw [qPowerFrobenius_app]
  change (f.left.app U).hom a ^ (Nat.card k) ^ m =
    (f.left.app U).hom (a ^ (Nat.card k) ^ m)
  rw [map_pow]

end FiniteFields.Schemes


