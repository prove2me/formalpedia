-- Prove2me | Definitions.hex_f0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentColumnWhittakerTransformNeZero
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentColumnWhittakerTransformNeZero
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T01:16:24.398544+00:00
-- url     : https://prove2.me/theorems/f0652294-7e2d-5652-84a7-c5635bfe870a
-- title:
--   Unipotent Column Whittaker Transform Ne Zero
-- statement:
--   Definitions and structural lemmas for Unipotent Column Whittaker Transform Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnipotentColumnWhittakerTransformNeZero.lean

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_0c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodicEqZeroOfFourierCoefficientsZeroStatement
import Definitions.hex_ad.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerCoefficientRationalMirabolicMulStatement
import Definitions.hex_d0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRationalMirabolicMovingRowToLastStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
namespace GlobalTheory.CuspGeneric
end GlobalTheory.CuspGeneric


