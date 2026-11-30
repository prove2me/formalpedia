-- Prove2me | Definitions.hex_5d.hex_a3.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_CondRd
-- name    : Development_AutomorphicArithmetic_FrobeniusLocalisation_CondRd
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-24T16:45:17.081813+00:00
-- url     : https://prove2.me/theorems/5da32f0b-df8a-43f3-a9e5-eacb98c92cd8
-- title:
--   Cond Rd
-- statement:
--   Definitions and structural lemmas for Cond Rd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusLocalisation/CondRd.lean

import Definitions.hex_bd.hex_4b.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_DiffDefs
import Definitions.hex_4b.hex_39.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_LogRdSum
import Definitions.hex_da.hex_7c.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_VdLe
import Definitions.hex_95.hex_cf.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_MemRam
import Definitions.hex_72.hex_43.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_VdFormula
import Definitions.hex_51.hex_bf.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_LayerBot
import Definitions.hex_7f.hex_82.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_CondESpec
import Definitions.hex_a8.hex_b5.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_CardImgOneDvd
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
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


