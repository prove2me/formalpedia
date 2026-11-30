-- Prove2me | Definitions.hex_91.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoScal
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoScal
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:18:00.221584+00:00
-- url     : https://prove2.me/theorems/91efd936-00eb-50aa-bb27-cf696eae7bec
-- title:
--   So Scal
-- statement:
--   Definitions and structural lemmas for So Scal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/SoScal.lean

import Definitions.hex_7d.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.X
def subEq {R R' X : Type} [CommRing R] [CommRing R'] [AddCommGroup X] [Module R X] [Module R' X]
    (Z : Submodule R X) (Z' : Submodule R' X) (hZ : ∀ x, x ∈ Z ↔ x ∈ Z') : Z ≃+ Z' where
  toFun x := ⟨x.1, (hZ _).1 x.2⟩
  invFun x := ⟨x.1, (hZ _).2 x.2⟩
  map_add' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl


