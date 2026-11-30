-- Prove2me | Definitions.hex_11.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ShaInjGen
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ShaInjGen
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T13:49:45.816149+00:00
-- url     : https://prove2.me/theorems/1156cf85-b9f9-51c2-b371-16f2ab115712
-- title:
--   Sha Inj Gen
-- statement:
--   Definitions and structural lemmas for Sha Inj Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/ShaInjGen.lean

import Definitions.hex_55.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ConjStable
import Definitions.hex_80.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_AdRepBaseLiftApply
import Definitions.hex_69.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_QocEquiv
import Definitions.hex_45.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ShaFamMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal Matrix
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.U3
def shaInj_mat {C : Type} [CommRing C] (t : C) : Matrix (Fin 3) (Fin 3) C := !![0, 0, 0; t, 0, 0; 0, -t, 0]


