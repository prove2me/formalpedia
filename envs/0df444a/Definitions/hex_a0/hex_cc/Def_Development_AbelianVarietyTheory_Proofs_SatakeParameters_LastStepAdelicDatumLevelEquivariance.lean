-- Prove2me | Definitions.hex_a0.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepAdelicDatumLevelEquivariance
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepAdelicDatumLevelEquivariance
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-17T23:37:46.478647+00:00
-- url     : https://prove2.me/theorems/a0cc10b9-ff23-5f79-a152-fe3c24139cbe
-- title:
--   Last Step Adelic Datum Level Equivariance
-- statement:
--   Definitions and structural lemmas for Last Step Adelic Datum Level Equivariance, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LastStepAdelicDatumLevelEquivariance.lean

import Mathlib
import Definitions.hex_68.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiTopEqProd
import Definitions.hex_45.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartDatumLevelPrimeInvariantMulLevelStatement
import Definitions.hex_2d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepLocalFactorLevelValuesTypePrimeStatement
import Definitions.hex_96.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnLastStepLocalFactorTwistPrimeLawStatement
import Definitions.hex_43.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepCharacterAtLevelDetMulLocalCharactersStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions Formalism.L2.Ker GlobalTheory.TwU GlobalTheory.TwV
namespace GlobalTheory.TwTop
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.TwTop
namespace GlobalTheory.TwTop
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.TwTop
end


