-- Prove2me | Definitions.hex_1e.hex_4d.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensFactorPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafTensFactorPf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:39:01.523245+00:00
-- url     : https://prove2.me/theorems/1e4d9626-d769-5774-8b88-6db6186069b4
-- title:
--   Leaf Tens Factor Pf
-- statement:
--   Definitions and structural lemmas for Leaf Tens Factor Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTensFactorPf.lean

import Definitions.hex_61.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairHtpyPf
import Definitions.hex_ba.hex_13.Def_Development_EtaleCohomology_TateTwists_EtaleTensorHomDescendsAlongTensorPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct DirectSum
namespace LateralTheory.E.LeafTensFactorPf
end LateralTheory.E.LeafTensFactorPf
namespace LateralTheory.E.LeafTensFactorPf
def toHom {R : Type} [CommRing R] {F G : Shv R} (φ : ∀ U : Scheme.{0}, Sec F U →+ Sec G U)
    (hnat : ∀ (V U : Scheme.{0}) (g : V ⟶ U) y, Sec.res g (φ U y) = φ V (Sec.res g y))
    (hsm : ∀ U (r : ULift.{1} R) y, φ U (r • y) = r • φ U y) : F ⟶ G :=
  ObjectProperty.homMk
    { app := fun U => ModuleCat.ofHom { toFun := φ (unop U), map_add' := map_add _, map_smul' := hsm (unop U) }
      naturality := fun U V g => by
        ext y
        exact (hnat _ _ g.unop y).symm }
end LateralTheory.E.LeafTensFactorPf


