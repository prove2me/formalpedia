-- Prove2me | Definitions.hex_72.hex_43.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_VdFormula
-- name    : Development_AutomorphicArithmetic_FrobeniusLocalisation_VdFormula
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-24T15:44:03.636979+00:00
-- url     : https://prove2.me/theorems/72431f9d-bf52-4515-8cd6-77462cc479f9
-- title:
--   Vd Formula
-- statement:
--   Definitions and structural lemmas for Vd Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusLocalisation/VdFormula.lean

import Definitions.hex_bd.hex_4b.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_DiffDefs
import Definitions.hex_9a.hex_9d.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_RhoArt
import Definitions.hex_3a.hex_09.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_LogPrimeIndep
import Definitions.hex_4b.hex_39.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_LogRdSum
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


