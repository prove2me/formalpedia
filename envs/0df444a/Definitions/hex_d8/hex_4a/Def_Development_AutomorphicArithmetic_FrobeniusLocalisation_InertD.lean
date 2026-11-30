-- Prove2me | Definitions.hex_d8.hex_4a.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_InertD
-- name    : Development_AutomorphicArithmetic_FrobeniusLocalisation_InertD
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-24T21:01:55.571932+00:00
-- url     : https://prove2.me/theorems/d84a4976-daa7-489c-8eb2-58d66434d722
-- title:
--   Inert D
-- statement:
--   Definitions and structural lemmas for Inert D, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusLocalisation/InertD.lean

import Definitions.hex_bd.hex_4b.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_DiffDefs
import Definitions.hex_d3.hex_bc.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_VdTameWild
import Definitions.hex_95.hex_cf.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_MemRam
import Definitions.hex_7f.hex_e8.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_DvdDiscrOfInertia
import Definitions.hex_69.hex_1b.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_CycAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.HF
open NumberField Ideal Formalism.HC Formalism.FrobeniusOrbits
open scoped Pointwise


