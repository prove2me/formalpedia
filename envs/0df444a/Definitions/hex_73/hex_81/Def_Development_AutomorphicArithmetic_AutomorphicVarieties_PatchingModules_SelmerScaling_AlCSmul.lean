-- Prove2me | Definitions.hex_73.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_AlCSmul
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_AlCSmul
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T07:40:24.715149+00:00
-- url     : https://prove2.me/theorems/7381f9b5-7f13-51db-88aa-a60198b36a60
-- title:
--   Al CSmul
-- statement:
--   Definitions and structural lemmas for Al CSmul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SelmerScaling/AlCSmul.lean

import Definitions.hex_ab.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_EpC
import Definitions.hex_0a.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_LinAlg
import Definitions.hex_cf.hex_1d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_FirstOrderLiftConstantPart
import Definitions.hex_2e.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_Claim2
import Definitions.hex_87.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_DualEx
import Definitions.hex_59.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_TpDual
import Definitions.hex_ed.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_ExistsSemilinearFunctionalNonzero
import Definitions.hex_cb.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_LiftsSub
import Definitions.hex_ff.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_AlSel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa


