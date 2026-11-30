-- Prove2me | Definitions.hex_82.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_IntIffNorm
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_IntIffNorm
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T14:39:14.433244+00:00
-- url     : https://prove2.me/theorems/82ba56ec-7200-5a49-a6bf-000fd37ef734
-- title:
--   Int Iff Norm
-- statement:
--   Definitions and structural lemmas for Int Iff Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/IntIffNorm.lean

import Definitions.hex_eb.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_UnramifiedCocycleIsCoboundaryOfBernoulliUnit
import Definitions.hex_f0.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_Counts
import Definitions.hex_2c.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_LemmaK
import Definitions.hex_95.hex_e9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsPrimitiveRootPow_85cddf4c39d1fc1a
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_c1.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_ExistsAb
import Definitions.hex_5a.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_DvrIntClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Odd UpperTheory.V.ML UpperTheory.V.X
open TensorProduct nonZeroDivisors


