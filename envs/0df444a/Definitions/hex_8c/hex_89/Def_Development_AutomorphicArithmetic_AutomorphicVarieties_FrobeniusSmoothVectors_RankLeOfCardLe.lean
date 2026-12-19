-- Prove2me | Definitions.hex_8c.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_RankLeOfCardLe
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_RankLeOfCardLe
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T12:56:55.941404+00:00
-- url     : https://prove2.me/theorems/8c89d4d3-dccd-5218-9131-32d1a1030253
-- title:
--   Rank Le Of Card Le
-- statement:
--   Definitions and structural lemmas for Rank Le Of Card Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/RankLeOfCardLe.lean

import Definitions.hex_ac.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FrobeniusSplitPrimeDatum
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_HthPlace
import Definitions.hex_bd.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_HlayPlace
import Definitions.hex_83.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_Imports
import Definitions.hex_44.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_CardClDual
import Definitions.hex_34.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_MuIff
import Definitions.hex_bf.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_GalCharBasic
import Definitions.hex_05.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_LevChar
import Definitions.hex_ae.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_PullOnto
import Definitions.hex_6a.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_GalOfCyc
import Definitions.hex_39.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_FnCycMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Base UpperTheory.V.Pr UpperTheory.V.Fr UpperTheory.V


