-- Prove2me | Definitions.hex_5f.hex_34.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsSectionRepresentingRelativeClass
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsSectionRepresentingRelativeClass
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T19:51:55.15902+00:00
-- url     : https://prove2.me/theorems/5f344fb2-92b4-4b06-99cc-b5044b9784e9
-- title:
--   Exists Section Representing Relative Class
-- statement:
--   Definitions and structural lemmas for Exists Section Representing Relative Class, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsSectionRepresentingRelativeClass.lean

import Mathlib
import Definitions.hex_5b.hex_30.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_FaceRes
import Definitions.hex_89.hex_4f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RelativeCohomologyIsTotalModelOfImage
import Definitions.hex_60.hex_ba.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_DoubleMappingCylinderCochainExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut UpperTheory.Et.Prd
noncomputable section
def cut (C : DC) (x : C.Tot) : C.Tot
  | 0, s => x 0 s
  | _ + 1, _ => 0
section Concrete
variable {R : Type} [CommRing R] {X : Scheme.{0}}
def rdF (Z : Sub (sch.obj X)) (hZ : ∀ (p q : ℕ) (W : Scheme.{0}) (t : W ⟶ X), Z.mem p W t → Z.mem q W t)
    (p : ℕ) (M : Shv R) : Fam Z (p + 1) M →+ Fam Z p M where
  toFun a := ⟨fun W t => a.1 W t, fun V W g t => a.2.1 V W g t, fun W t h => a.2.2 W t (hZ _ _ _ _ h)⟩
  map_zero' := rfl
  map_add' _ _ := rfl
end Concrete
end


