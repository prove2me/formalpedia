-- Prove2me | Definitions.hex_53.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTatePeriodConjRatioUnramifiedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTatePeriodConjRatioUnramifiedStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T02:27:25.465754+00:00
-- url     : https://prove2.me/theorems/53e5109f-cec0-5aab-b4a4-b5d77ed50ed4
-- title:
--   Lubin Tate Period Conj Ratio Unramified Statement
-- statement:
--   Definitions and structural lemmas for Lubin Tate Period Conj Ratio Unramified Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LubinTatePeriodConjRatioUnramifiedStatement.lean

import Mathlib
import Definitions.hex_c6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTatePeriodConjRatioUnramified
import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_15.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamPeriodRingFieldTPowFiltrationUnitsStatement
import Definitions.hex_db.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsThetaDeRhamFilZeroSurjectiveStatement
import Definitions.hex_3d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedOfFrobeniusIterateFixedFilZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per


