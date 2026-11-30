-- Prove2me | Definitions.hex_ac.hex_3d.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_MuSplitsCfacts
-- name    : Development_AutomorphicArithmetic_FrobeniusLocalisation_MuSplitsCfacts
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:21:40.164368+00:00
-- url     : https://prove2.me/theorems/ac3d0809-1eb4-5ae7-bee6-d62c4b5d06dc
-- title:
--   Mu Splits Cfacts
-- statement:
--   Definitions and structural lemmas for Mu Splits Cfacts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusLocalisation/MuSplitsCfacts.lean

import Definitions.hex_4c.hex_97.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_MuDefs
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IsRationalUnitaryDeterminantMap
import Definitions.hex_b3.hex_68.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_MuNotdvdmuWofunramified
import Definitions.hex_af.hex_e8.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_MuIsRteqoneofsubmem
import Definitions.hex_8c.hex_e4.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_splitComplete
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.HF
open NumberField IsDedekindDomain Formalism.HC Formalism.L2.Host GlobalTheory.Mem.Chr GlobalTheory
open scoped Pointwise


