-- Prove2me | Definitions.hex_28.hex_f5.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LimitCompactOfCofilteredCartesianAffineTransitio
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_LimitCompactOfCofilteredCartesianAffineTransitio
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T11:54:03.038356+00:00
-- url     : https://prove2.me/theorems/28f52345-1531-4cd8-916e-7628f9bdfdd6
-- title:
--   Limit Compact Of Cofiltered Cartesian Affine Transitio
-- statement:
--   Definitions and structural lemmas for Limit Compact Of Cofiltered Cartesian Affine Transitio, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/LimitCompactOfCofilteredCartesianAffineTransitio.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
noncomputable def toConst {I : Type} [SmallCategory I] (D : I ⥤ Scheme.{0}) {j i0 : I}
    (e0 : j ⟶ i0) : Over.forget j ⋙ D ⟶ (Functor.const (Over j)).obj (D.obj i0) where
  app k := D.map (k.hom ≫ e0)
  naturality k k' f := by
    have := Over.w f
    simp only [Functor.comp_map, Over.forget_map, Functor.const_obj_map, Category.comp_id,
      Functor.comp_obj, Over.forget_obj, Functor.const_obj_obj]
    rw [← D.map_comp, reassoc_of% this]


