-- Prove2me | Definitions.hex_0d.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_DirGPowOne
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_DirGPowOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:23:52.589597+00:00
-- url     : https://prove2.me/theorems/0d8e88d1-0d98-5e4d-87c4-ed752799d0f9
-- title:
--   Dir GPow One
-- statement:
--   Definitions and structural lemmas for Dir GPow One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/DirGPowOne.lean

import Definitions.hex_32.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcDefs
import Definitions.hex_6a.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_EtaKer
import Definitions.hex_4c.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_HostNumber
import Definitions.hex_12.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CongrFacts
import Definitions.hex_b1.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcOmDir
import Definitions.hex_7e.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcDirData
import Definitions.hex_c9.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcDirVal
import Definitions.hex_05.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_Th1Facts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.X


