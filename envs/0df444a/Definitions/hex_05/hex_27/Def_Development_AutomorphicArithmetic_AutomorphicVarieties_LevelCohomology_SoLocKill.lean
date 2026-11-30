-- Prove2me | Definitions.hex_05.hex_27.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoLocKill
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoLocKill
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T14:01:58.668293+00:00
-- url     : https://prove2.me/theorems/05272a6e-4a8d-5792-8c64-9f50b71a78c8
-- title:
--   So Loc Kill
-- statement:
--   Definitions and structural lemmas for So Loc Kill, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/SoLocKill.lean

import Definitions.hex_7d.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoDefs
import Definitions.hex_69.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoContLev
import Definitions.hex_8b.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoLevFacts
import Definitions.hex_7d.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoLocCard
import Definitions.hex_91.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoScal
import Definitions.hex_59.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoDualEmb
import Definitions.hex_18.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoDecNe
import Definitions.hex_4b.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_QoFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.X
def lkRepZ {O Γ M : Type} [CommRing O] [Group Γ] [AddCommGroup M] [Module O M] (N : ℕ) [Module (ZMod N) M]
    (ρ : Representation O Γ M) : Representation (ZMod N) Γ M where
  toFun g := (ρ g).toAddMonoidHom.toZModLinearMap N
  map_one' := LinearMap.ext fun m => by
    show ρ 1 m = m
    rw [map_one, Module.End.one_apply]
  map_mul' g h := LinearMap.ext fun m => by
    show ρ (g * h) m = ρ g (ρ h m)
    rw [map_mul, Module.End.mul_apply]


