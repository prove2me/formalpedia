-- Prove2me | Definitions.hex_af.hex_13.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_DiffEKSupp
-- name    : Development_AutomorphicArithmetic_FrobeniusLocalisation_DiffEKSupp
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-24T19:26:57.157734+00:00
-- url     : https://prove2.me/theorems/af1329ae-38d7-476b-a318-f57a481c9c71
-- title:
--   Diff EKSupp
-- statement:
--   Definitions and structural lemmas for Diff EKSupp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusLocalisation/DiffEKSupp.lean

import Definitions.hex_bd.hex_4b.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_DiffDefs
import Definitions.hex_b1.hex_7c.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_DiffMult
import Definitions.hex_95.hex_cf.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_MemRam
import Definitions.hex_d5.hex_66.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_DiscrK
import Definitions.hex_1b.hex_1b.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_KcDiff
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


