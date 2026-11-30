-- Prove2me | Definitions.hex_7c.hex_b8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RelativeCupProductLevelwiseCompat
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_RelativeCupProductLevelwiseCompat
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:47:37.129769+00:00
-- url     : https://prove2.me/theorems/7cb8a807-e700-511d-a7ba-896c7c2732d3
-- title:
--   Relative Cup Product Levelwise Compat
-- statement:
--   Definitions and structural lemmas for Relative Cup Product Levelwise Compat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/RelativeCupProductLevelwiseCompat.lean

import Mathlib
import Definitions.hex_5b.hex_30.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_FaceRes
import Definitions.hex_47.hex_06.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ColumnExactZeroOfTotalExactOfVerticalZero
import Definitions.hex_07.hex_f2.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MemPullbackImageIffFactorsThroughOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut UpperTheory.Et.Prd
def lvl {R : Type} [CommRing R] {E : Spc} {p : ℕ} (Z : Sub E)
    (Z' : Sub (disc.obj (E.obj (op (SimplexCategory.mk p)))))
    (h : ∀ (W : Scheme.{0}) (z : Sx E p W), Z'.mem 0 W z ↔ Z.mem p W z) (M : Shv R) :
    Fam Z p M ≃+ Fam Z' 0 M where
  toFun a := ⟨a.1, a.2.1, fun U x hx => a.2.2 U x ((h U x).1 hx)⟩
  invFun a := ⟨a.1, a.2.1, fun U x hx => a.2.2 U x ((h U x).2 hx)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl


