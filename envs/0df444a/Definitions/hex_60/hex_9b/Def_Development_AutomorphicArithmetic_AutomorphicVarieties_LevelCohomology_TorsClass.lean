-- Prove2me | Definitions.hex_60.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_TorsClass
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_TorsClass
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:56:36.851478+00:00
-- url     : https://prove2.me/theorems/609b27d7-06f5-5cec-a631-7ee454ded2fa
-- title:
--   Tors Class
-- statement:
--   Definitions and structural lemmas for Tors Class, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/TorsClass.lean

import Definitions.hex_eb.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_UnramifiedCocycleIsCoboundaryOfBernoulliUnit
import Definitions.hex_f0.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_Counts
import Definitions.hex_2c.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_LemmaK
import Definitions.hex_95.hex_e9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsPrimitiveRootPow_85cddf4c39d1fc1a
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_6b.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_KwlOnto
import Definitions.hex_1c.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Control
import Definitions.hex_41.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ContTw
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_4b.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_QoFacts
import Definitions.hex_e0.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_FixLev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Odd UpperTheory.V.ML UpperTheory.V.X


