-- Prove2me | Definitions.hex_42.hex_28.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_GlobalGen
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_GlobalGen
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:18:42.90205+00:00
-- url     : https://prove2.me/theorems/42283cd0-b667-5e3e-aa97-7279b0502725
-- title:
--   Global Gen
-- statement:
--   Definitions and structural lemmas for Global Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/GlobalGen.lean

import Mathlib
import Definitions.hex_65.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheafAlt
import Definitions.hex_5d.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_Generation
import Theorems.hex_e8.hex_3b.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_X_mem
import Theorems.hex_b2.hex_a7.Thm_GroundTheory_Arith_SchemeCoh_tensorBasisMap_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
section Res
variable {X : Scheme.{u}}
end Res
namespace ProjSpace
variable {A : Type u} [CommRing A] {n : ℕ}
abbrev yR (k j : Fin (n + 1)) : Γ(projectiveSpace A n, stdOpen A n k) :=
  ProjTwist.ratio (grading A n) (X_mem k) (X_mem j)
def upowS (k : Fin (n + 1)) (m : ℤ) :
    ((preMod (projectiveSpace A n)).obj (twistingSheaf (grading A n) m)).obj (op (stdOpen A n k)) :=
  ProjTwist.upow (grading A n) (X_mem k) m
def twistLinear (G : (projectiveSpace A n).Modules) (j : Fin (n + 1)) (q : ℤ) :
    Γ(G, stdOpen A n j) →ₗ[Γ(projectiveSpace A n, stdOpen A n j)] Γ(twist G q, stdOpen A n j) where
  toFun := tensorBasisMap G (twistingSheaf (grading A n) q) (upowS j q)
    (le_rfl : stdOpen A n j ≤ stdOpen A n j)
  map_add' := map_add _
  map_smul' r m := tensorBasisMap_smul _ r m
end ProjSpace
end
end GroundTheory.Arith.SchemeCoh


