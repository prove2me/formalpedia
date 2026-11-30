-- Prove2me | Definitions.hex_d0.hex_51.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_RamEq
-- name    : Development_AutomorphicArithmetic_FrobeniusLocalisation_RamEq
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-24T21:15:08.35045+00:00
-- url     : https://prove2.me/theorems/d0519941-356a-4516-bf4c-5e5beb1f99e8
-- title:
--   Ram Eq
-- statement:
--   Definitions and structural lemmas for Ram Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusLocalisation/RamEq.lean

import Definitions.hex_bd.hex_4b.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_DiffDefs
import Definitions.hex_95.hex_cf.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_MemRam
import Definitions.hex_d8.hex_4a.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_InertD
import Definitions.hex_d7.hex_bb.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_inertQ
import Definitions.hex_7f.hex_82.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_CondESpec
import Definitions.hex_4b.hex_39.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_LogRdSum
import Definitions.hex_51.hex_bf.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_LayerBot
import Definitions.hex_7f.hex_e8.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_DvdDiscrOfInertia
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


