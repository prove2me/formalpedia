-- Prove2me | Definitions.hex_e4.hex_70.Def_AlgebraicGeometry_SmoothConnectedEtaleChart_SmoothEtaleChartsWithConnectedFibers
-- name    : AlgebraicGeometry_SmoothConnectedEtaleChart_SmoothEtaleChartsWithConnectedFibers
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:08.877641+00:00
-- url     : https://prove2.me/theorems/e4708ac4-fe46-5e6f-951a-ad2ede12d747
-- title:
--   Étale charts of a smooth morphism by smooth affine morphisms with a section and connected fibres
-- statement:
--   Let $f:X\to S$ be a morphism of schemes. A `SmoothConnectedEtaleChart f` consists of affine schemes $U$, $V$ and morphisms
--
--   - $U\to X$ and $V\to S$, both étale;
--   - $U\to V$ smooth with geometrically connected fibres, with a section $V\to U$;
--   - such that the square $U\to X\xrightarrow{f}S$, $U\to V\to S$ commutes.
--
--   The file only defines the structure; existence around a point (for $f$ smooth) is a separate statement.
-- source:
--   Stacks Project, chapter More on Morphisms (chapter PDF compiled 2026-07-14), Lemma 38.8 (tag 0EY4), p. 113. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Étale charts of a smooth morphism by smooth affine morphisms with a section and connected fibres -/

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry

/-- An étale chart of `f` by a smooth morphism of affine schemes with geometrically connected fibres and a section, over an étale chart of the base. -/
structure SmoothConnectedEtaleChart {X S : Scheme.{u}} (f : X ⟶ S) where
  U : Scheme.{u}
  V : Scheme.{u}
  toX : U ⟶ X
  toV : U ⟶ V
  toS : V ⟶ S
  «section» : V ⟶ U
  etale_toX : Etale toX
  etale_toS : Etale toS
  affine_U : IsAffine U
  affine_V : IsAffine V
  smooth_toV : Smooth toV
  connected_fibers : GeometricallyConnected toV
  commutes : toX ≫ f = toV ≫ toS
  section_comp : «section» ≫ toV = 𝟙 V

end AlgebraicGeometry


