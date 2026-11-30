-- Prove2me | Definitions.hex_e8.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CountIV
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CountIV
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T14:30:07.663192+00:00
-- url     : https://prove2.me/theorems/e8c5f044-f217-5d53-98b0-ddfe5150b221
-- title:
--   Count IV
-- statement:
--   Definitions and structural lemmas for Count IV, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/CountIV.lean

import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
import Definitions.hex_fb.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_IvField
import Definitions.hex_bd.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostOdd
import Definitions.hex_43.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_BchiFacts
import Definitions.hex_7a.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LossLe
import Definitions.hex_1e.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostIndex
import Definitions.hex_93.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_LiftGens
import Definitions.hex_2d.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_H0LocalCardBoundedOfClsKerLeKer
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_FactLeLog
import Definitions.hex_01.hex_75.Def_Formalism_GaloisCohomology_GaloisCohomologyProofs_LdataNonempty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV


