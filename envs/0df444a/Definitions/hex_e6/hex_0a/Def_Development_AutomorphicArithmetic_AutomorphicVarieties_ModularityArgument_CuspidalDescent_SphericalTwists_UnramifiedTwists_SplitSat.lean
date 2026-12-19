-- Prove2me | Definitions.hex_e6.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalDescent_SphericalTwists_UnramifiedTwists_SplitSat
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalDescent_SphericalTwists_UnramifiedTwists_SplitSat
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T02:12:03.966221+00:00
-- url     : https://prove2.me/theorems/e60a26a8-4a0b-51d0-bfa8-05cb2c0e7e68
-- title:
--   Split Sat
-- statement:
--   Definitions and structural lemmas for Split Sat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalDescent/SphericalTwists/UnramifiedTwists/SplitSat.lean

import Definitions.hex_88.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalDescent_SphericalTwists_RowProps
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterSphericalProductSpehQuotients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual GlobalTheory.WeilDeligne GlobalTheory.LFun GlobalTheory.PRep UpperTheory.V.Af.Gu


