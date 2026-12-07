-- Prove2me | Definitions.hex_6b.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_KwlOnto
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_KwlOnto
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:36:16.611483+00:00
-- url     : https://prove2.me/theorems/6bd7c665-54b2-5bee-9604-1cb4cee542e2
-- title:
--   Kwl Onto
-- statement:
--   Definitions and structural lemmas for Kwl Onto, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/KwlOnto.lean

import Definitions.hex_eb.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_UnramifiedCocycleIsCoboundaryOfBernoulliUnit
import Definitions.hex_f0.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_Counts
import Definitions.hex_2c.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_LemmaK
import Definitions.hex_95.hex_e9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsPrimitiveRootPow_85cddf4c39d1fc1a
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_94.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_KwAbsRam
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_a7.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsOnto
import Mathlib.RingTheory.ZMod.UnitsCyclic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Odd UpperTheory.V.ML UpperTheory.V.X


