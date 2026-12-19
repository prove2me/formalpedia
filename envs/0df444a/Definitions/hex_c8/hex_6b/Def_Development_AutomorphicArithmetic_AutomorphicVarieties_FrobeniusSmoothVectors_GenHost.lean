-- Prove2me | Definitions.hex_c8.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_GenHost
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_GenHost
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T12:56:09.381145+00:00
-- url     : https://prove2.me/theorems/c86b74bc-66c2-5e55-9d34-f44302b32f25
-- title:
--   Gen Host
-- statement:
--   Definitions and structural lemmas for Gen Host, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/GenHost.lean

import Definitions.hex_ac.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FrobeniusSplitPrimeDatum
import Definitions.hex_ef.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_DyadicCharacterPowerNeOne
import Definitions.hex_94.hex_2d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_HostEx
import Definitions.hex_5f.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_PsiBar
import Definitions.hex_ec.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompIne
import Definitions.hex_2b.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompCond
import Definitions.hex_f6.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_PlacesQ
import Definitions.hex_9c.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcCycKFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Base UpperTheory.V.Pr UpperTheory.V.Fr UpperTheory.V
section SlopeTestRemainingChoices
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
end SlopeTestRemainingChoices


