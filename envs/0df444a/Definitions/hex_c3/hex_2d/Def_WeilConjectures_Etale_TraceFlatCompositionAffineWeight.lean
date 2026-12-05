-- Prove2me | Definitions.hex_c3.hex_2d.Def_WeilConjectures_Etale_TraceFlatCompositionAffineWeight
-- name    : WeilConjectures_Etale_TraceFlatCompositionAffineWeight
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:42:00.650556+00:00
-- url     : https://prove2.me/theorems/c32d0645-f260-5463-ae5e-e40efb1a13e7
-- title:
--   Two identities for an affine tower over an algebraically closed field
-- statement:
--   For $K\to R\to S$ finite, with $R\to S$ flat and an $R$-algebra map $R\to K$ over $K$: the point $\operatorname{Spec}K\to\operatorname{Spec}R$ is a section of $\operatorname{Spec}R\to\operatorname{Spec}K$, and $\operatorname{Spec}S\to\operatorname{Spec}R\to\operatorname{Spec}K$ is $\operatorname{Spec}S\to\operatorname{Spec}K$ (private lemmas).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6a.hex_0e.Def_WeilConjectures_Etale_TraceFlatFibreWeightTensor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Two identities for an affine tower over an algebraically closed field -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale.TraceFlat

variable {K R S : Type} [Field K] [IsAlgClosed K] [CommRing R] [CommRing S]
  [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
  [Algebra R K] [IsScalarTower K R K]
  [Module.Finite K R] [Module.Finite K S] [Module.Finite R S] [Module.Flat R S]

local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap K R))
local notation "fg" => Spec.map (CommRingCat.ofHom (algebraMap K S))
local notation "a" => Spec.map (CommRingCat.ofHom (algebraMap R K))
local notation "one" => 𝟙 (Spec (CommRingCat.of K))

omit [IsAlgClosed K] in
private theorem rational_section : a ≫ g = one := by
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  exact (IsScalarTower.algebraMap_eq K R K).symm.trans Algebra.algebraMap_self

omit [IsAlgClosed K] [Algebra R K] [IsScalarTower K R K]
  [Module.Finite K R] [Module.Finite K S] [Module.Finite R S] [Module.Flat R S] in
private theorem affine_tower_comp : f ≫ g = fg := by
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq K R S).symm)

end WeilConjectures.Etale.TraceFlat


