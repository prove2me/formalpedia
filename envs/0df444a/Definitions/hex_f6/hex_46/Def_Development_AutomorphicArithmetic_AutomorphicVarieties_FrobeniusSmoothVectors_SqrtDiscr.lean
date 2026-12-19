-- Prove2me | Definitions.hex_f6.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_SqrtDiscr
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_SqrtDiscr
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T12:45:20.671681+00:00
-- url     : https://prove2.me/theorems/f6467737-b6b2-52c7-a462-580dab7e7094
-- title:
--   Sqrt Discr
-- statement:
--   Definitions and structural lemmas for Sqrt Discr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/SqrtDiscr.lean

import Definitions.hex_ac.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FrobeniusSplitPrimeDatum
import Definitions.hex_36.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DatFacts
import Definitions.hex_f0.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_SubSmulMulSubSmulEqZeroOfQuadratic
import Definitions.hex_95.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_GdFacts
import Definitions.hex_b1.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_dvrFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Base UpperTheory.V.Pr UpperTheory.V.Fr UpperTheory.V


